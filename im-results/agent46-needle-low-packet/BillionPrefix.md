# Exact one-billion-update Space Needle prefix (2026-12-01)

The recursive low-word packet evaluator completed 1,000,000,000 successful shifted-counter updates from b=6 (itself one update after b=3). No terminal power of two was encountered; no uncertain packet needed direct fallback on the 900M extension from the independently reproduced 100M checkpoint. The final counter has 941,155,704 binary digits. This exceeds the repository's previously documented 100M authentic forward prefix by a factor of ten, not a claim about external world-record status.

All arithmetic uses GMP integers. Every packet chooses each valuation from sufficient low bits and checks it against a certified lower bound on log2(b) before composition; the resulting rational affine image is exactly integral. SHA-256 is only a reproducibility checksum, not a proof of branch choices. The companion Lean checker proves the generic arithmetic packet soundness; the concrete billion-update run has not been replayed in Lean.

| n from b=6 | bit length | sum(v+1) | max v | b mod 1000000007 | SHA256 |
|---:|---:|---:|---:|---:|---|
|100000000|94125050|199965228|25|596789511|627e09c5bb1fbf93fe18ed3f2a2feaff45a16f139282364e07831337766acce1|
|200000000|188235466|399985875|25|436025408|97effddd06204d83ceae290cf9fc48f876356b030f96f399a5e431f6d7e5946b|
|600000000|564695495|1200000545|27|301271542|ec4ef08074ce45ff307fd44cb599abc6199458e1b96cc1ae9d88e7cfaa30bd10|
|800000000|752923745|1600014302|28|402977049|cd894e5afa2c5ad0721f74808ab6d18e881bf38d5ab42ad7cb89150976d8d731|
|1000000000|941155704|2000008375|28|518678489|9ce0c7b1a78e8b4b6e02cff3e7fcecfd00cded07411e2a2bd3d0f0f5549acbfb|

The 900M extension used 45 balanced 20M-update packets and zero direct fallbacks, with reported evaluator wall time 831.258 s including checkpoint hashing but excluding the last checkpoint's write. The tool runtime was shared with other local proof work. Reproduce:

    g++ -std=c++17 -O3 needle-packet.cpp -lgmpxx -lgmp -lcrypto -o needle-packet
    ./needle-packet 100000000 10000000 64 4 - orbit.bin
    ./needle-packet 1000000000 20000000 64 4 orbit.bin billion.bin

At n=10^9, terminal exclusion is still finite; there is no all-time root decision, canonical coverage decrement, or new exact BB(6) value. The exact integer is regenerable with the committed program; we have not committed the roughly 118 MB binary state.
