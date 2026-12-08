#!/bin/sh
# Compatibility for the published replay command. New targets use verify.conf.
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 1
exec "$here/../../verify" "${here##*/}" "$@"
