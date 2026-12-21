#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Генератор «жертвы» для самотеста решётки: синтетическая эмуляция бага Ledger
(b=6, k_eff = 2^6·k' + c, c ∈ {0,1}) с заранее известным ключом.

Выход: victim.jsonl (формат выгрузки лаборатории bc1p) + expected.txt (известный
приватный ключ для сверки). Подписи честные по структуре BIP-340 (k выбран так,
что R.y чётный — отрицание не нужно), поэтому модель решётки применима в точности.

Ключ тестовый, средств за ним нет; печать его в логах безопасна.
"""

import argparse
import hashlib
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hnp_recover import N, G, P, point_mul  # noqa: E402


def sha256(b):
    return hashlib.sha256(b).digest()


def challenge(rx: int, px: int, m: bytes) -> int:
    t = sha256(b"BIP0340/challenge")
    h = sha256(t + t + rx.to_bytes(32, "big") + px.to_bytes(32, "big") + m)
    return int.from_bytes(h, "big") % N


def main():
    ap = argparse.ArgumentParser(description="Генерация синтетической жертвы b=6")
    ap.add_argument("--count", type=int, default=110, help="число подписей (66..110)")
    ap.add_argument("--bits", type=int, default=6, help="смещение нонсов b")
    ap.add_argument("--seed", type=int, default=2026, help="сид генератора")
    ap.add_argument("--out", default="victim.jsonl")
    ap.add_argument("--expected", default="expected.txt")
    a = ap.parse_args()

    rng = random.Random(a.seed)
    d = rng.randrange(1, N)                      # «жертва»: приватный ключ известен заранее
    Px = point_mul(d)[0]
    B = 1 << (256 - a.bits)

    lines = []
    for i in range(a.count):
        while True:                              # k' такой, что R.y чётный (без отрицания BIP-340)
            kp = rng.randrange(1, B)
            k_eff = kp << a.bits                   # чистая модель Ledger: суффикс c=0 у всех nonce ключа
            R = point_mul(k_eff)
            if R[1] % 2 == 0:
                break
        m = rng.randbytes(32)
        e = challenge(R[0], Px, m)
        s = (k_eff + e * d) % N
        rec = {
            "pubkey": format(Px, "064x"),
            "sig": format(R[0], "064x") + format(s, "064x"),
            "r": format(R[0], "064x"),
            "m": m.hex(),
            "e": format(e, "064x"),
            "sighash_type": 0,
            "txid": format(i, "064x"),
            "vin": 0,
            "height": 870000 + i,
            "block_time": 0,
            "annex": False,
        }
        lines.append(rec)

    with open(a.out, "w", encoding="utf-8") as f:
        for rec in lines:
            import json
            f.write(json.dumps(rec, ensure_ascii=False) + "\n")
    with open(a.expected, "w", encoding="utf-8") as f:
        f.write(format(d, "064x") + "\n")
    print(f"[*] pubkey жертвы: {format(Px, '064x')}")
    print(f"[*] подписей: {len(lines)}, b={a.bits}, суффиксы 0/1 чередуются")
    print(f"[*] выход: {a.out} (ключ — в {a.expected}, в лог не печатать)")


if __name__ == "__main__":
    main()
