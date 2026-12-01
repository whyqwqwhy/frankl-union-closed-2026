"""Exact enumeration of the 24-vertex linear 3-uniform counterexample."""

def part1_verify_astra12_cex() -> None:
    print("=== 1. FULL CLOSURE VERIFICATION OF ASTRA #12 24-VERTEX DELTA=4 CEX ===", flush=True)
    # Vertices 0..7 = Z_8 core; 8+2i, 9+2i = a_i, b_i
    n = 24
    edges = []
    for i in range(8):
        e = (1 << i) | (1 << ((i + 1) % 8)) | (1 << ((i + 3) % 8))
        edges.append(e)
    for i in range(8):
        e = (1 << i) | (1 << (8 + 2 * i)) | (1 << (9 + 2 * i))
        edges.append(e)
    # Verify linear & 3-uniform & Delta=4
    deg = [0] * n
    for idx, e in enumerate(edges):
        assert e.bit_count() == 3
        for v in range(n):
            if (e >> v) & 1:
                deg[v] += 1
        for e2 in edges[idx + 1:]:
            assert (e & e2).bit_count() <= 1
    assert max(deg) == 4 and min(deg) == 1
    # Full union closure of 16 edges
    F = {0}
    for e in edges:
        F |= {s | e for s in F}
    cnt = len(F)
    surplus = sum(2 * s.bit_count() - n for s in F)
    # Vertex frequencies
    vfreq = [0] * n
    for s in F:
        m = s
        while m:
            lsb = m & -m
            vfreq[lsb.bit_length() - 1] += 1
            m ^= lsb
    core_f = vfreq[0]
    leaf_f = vfreq[8]
    print(f"  |F| = {cnt} (expect 4595) | sum(2|A|-24) = {surplus} (expect -408)", flush=True)
    print(f"  E[|A|] = {(sum(s.bit_count() for s in F))/cnt:.6f} < 12.000000", flush=True)
    print(f"  Core vertex freq = {core_f}/{cnt} = {core_f/cnt:.6f} (> 0.5! Frankl STILL holds!)", flush=True)
    print(f"  Leaf vertex freq = {leaf_f}/{cnt} = {leaf_f/cnt:.6f}", flush=True)
    assert cnt == 4595 and surplus == -408
    # Also check size-dominance on this CEX!
    sd_fails = 0
    for k in range(n // 2):
        lo = sum(1 for s in F if s.bit_count() <= k)
        hi = sum(1 for s in F if s.bit_count() >= n - k)
        if lo > hi:
            sd_fails += 1
    print(f"  Size-dominance failures on 24-vtx CEX: {sd_fails}", flush=True)



if __name__ == "__main__":
    part1_verify_astra12_cex()
