"""Promotherusv2 - a deobfuscator for the Prometheus Lua obfuscator
(github.com/prometheus-lua/Prometheus)."""

__version__ = "1.0.0"


def deobfuscate_source(src, log=lambda msg: None):
    from .deobfuscate import deobfuscate_source as _impl
    return _impl(src, log=log)
