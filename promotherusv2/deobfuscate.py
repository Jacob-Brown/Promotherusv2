"""Orchestrates the deobfuscation pipeline."""
from .parser import parse
from .unparser import unparse
from .scope import analyze
from .fold import fold_tree
from . import constarray, encryptstrings, splitstrings, proxify, antitamper, cleanup


def deobfuscate_tree(root, log=lambda msg: None, max_iter=12):
    analyze(root)
    for it in range(max_iter):
        changed = False
        fold_tree(root, numbers_only=True)
        fold_tree(root)
        if constarray.process_constarray_systems(root):
            changed = True
            log("constarray")
        if constarray.inline_constant_tables(root):
            changed = True
            log("inline tables")
        if encryptstrings.apply(root):
            changed = True
            log("decrypt strings")
        # CFF / VM passes (see cff.py / vm.py). CFF first: it inlines native
        # VM runtime literals and exposes proxify/split patterns in blocks.
        try:
            from . import cff as _cff
            if _cff.apply(root):
                changed = True
                log("cff deflattened")
        except Exception as e:
            log(f"cff pass failed: {e!r}")
        try:
            from . import vm as _vm
            if _vm.apply(root):
                changed = True
                log("vm devirtualized")
        except Exception as e:
            log(f"vm pass failed: {e!r}")
        if splitstrings.apply(root):
            changed = True
            log("split strings")
        if proxify.apply(root):
            changed = True
            log("proxify locals")
        if antitamper.apply(root):
            changed = True
            log("anti-tamper/watermark removed")
        fold_tree(root)
        if not changed:
            break
    cleanup.apply(root)
    fold_tree(root)
    cleanup.apply(root)
    cleanup.rename_variables(root)
    return root


def deobfuscate_source(src, log=lambda msg: None):
    root = parse(src)
    deobfuscate_tree(root, log=log)
    return unparse(root)
