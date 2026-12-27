#!/bin/sh
# Makes the signatures that tests/signature.rs puts into programs: CMS with one certificate for RSA and one for elliptic
# curves, once as DER and once as BER with lengths that are only known at the end, as Apple's tools write it.
#
# The keys are made here and thrown away. Every run gives other bytes; no test depends on them. Needs OpenSSL 1.1 or later.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"

openssl req -x509 -newkey rsa:2048 -nodes -keyout rsa.key -out rsa.pem -days 3650 -subj "/CN=Firefly test, RSA" 2>/dev/null
openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:P-256 -nodes -keyout ec.key -out ec.pem -days 3650 \
    -subj "/CN=Firefly test, elliptic curves" 2>/dev/null
printf 'what is signed' > content
sign() {
    openssl cms -sign -binary -nodetach -in content -md sha256 -signer rsa.pem -inkey rsa.key -signer ec.pem -inkey ec.key \
        -outform DER "$@"
}
sign -out "$here/signature.der"
sign -stream -out "$here/signature.ber"
openssl cms -verify -noverify -inform DER -in "$here/signature.der" -out /dev/null
openssl cms -verify -noverify -inform DER -in "$here/signature.ber" -out /dev/null
