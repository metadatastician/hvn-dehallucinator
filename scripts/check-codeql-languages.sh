#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Compare the advanced CodeQL matrix to tracked source. Rocq, Idris2, Zig,
# Haskell and the other proof languages have separate checkers.
set -euo pipefail
export LC_ALL=C

tracked() {
    [[ -n $(git ls-files -- "$@") ]]
}

if tracked '*.py' '*.pyi' '*.pyw' '*.pyx' '*.ipynb'; then
    echo 'Unexpected Python source or notebook in the HVN tree' >&2
    exit 1
fi

expected=$(
    if tracked '.github/workflows/*.yml' '.github/workflows/*.yaml' '**/action.yml' '**/action.yaml'; then echo actions; fi
    if tracked '*.c' '*.cc' '*.cpp' '*.cxx' '*.h' '*.hpp'; then echo c-cpp; fi
    if tracked '*.cs'; then echo csharp; fi
    if tracked '*.go'; then echo go; fi
    if tracked '*.java' '*.kt' '*.kts'; then echo java-kotlin; fi
    if tracked '*.js' '*.jsx' '*.ts' '*.tsx' '*.cjs' '*.mjs' '*.cts' '*.mts'; then echo javascript-typescript; fi
    if tracked '*.rb'; then echo ruby; fi
    if tracked '*.rs'; then echo rust; fi
    if tracked '*.swift'; then echo swift; fi
)
configured=$(yq -er '.jobs.analyze.strategy.matrix.include[].language' .github/workflows/codeql.yml)
diff -u <(printf '%s\n' "$expected" | sort) <(printf '%s\n' "$configured" | sort) || {
    echo 'CodeQL matrix differs from the supported languages present in the tracked tree' >&2
    exit 1
}
# Go, Kotlin and Swift require a build to extract their sources.
require_build() {
    local language=$1 mode
    mode=$(LANGUAGE="$language" yq -r '.jobs.analyze.strategy.matrix.include[] | select(.language == strenv(LANGUAGE)) | ."build-mode"' .github/workflows/codeql.yml)
    case "$mode" in
        autobuild|manual) return 0 ;;
        *) echo "CodeQL $language requires autobuild or manual for these sources" >&2; return 1 ;;
    esac
}
if tracked '*.kt' '*.kts'; then require_build java-kotlin; fi
if tracked '*.go'; then require_build go; fi
if tracked '*.swift'; then require_build swift; fi
if tracked '*.rs' && ! tracked 'Cargo.toml' '*/Cargo.toml' 'rust-project.json' '*/rust-project.json'; then
    echo 'Rust CodeQL needs a Cargo manifest or rust-project.json' >&2
    exit 1
fi
printf 'CodeQL languages match tracked sources: %s\n' "$(tr '\n' ' ' <<< "$configured")"
