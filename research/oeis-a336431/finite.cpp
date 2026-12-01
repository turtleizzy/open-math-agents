#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>

int main() {
    constexpr int limit = 5186160;
    std::vector<int> cap(limit + 1);
    for (int d = 1; d <= limit; ++d)
        for (int m = d; m <= limit; m += d)
            if (d <= cap[m] + 1) cap[m] += d;
    const int words = limit / 64 + 1;
    std::vector<uint64_t> practical(words), one(words), two(words);
    for (int p = 1; p <= limit; ++p)
        if (cap[p] >= p) practical[p / 64] |= uint64_t(1) << (p % 64);
    auto include = [&](int delta) {
        int shift = delta % 64, offset = delta / 64;
        for (int w = offset; w < words; ++w) {
            auto bits = practical[w-offset] << shift;
            if (shift && w > offset) bits |= practical[w-offset-1] >> (64-shift);
            two[w] |= one[w] & bits;
            one[w] |= bits;
        }
    };
    for (int k = 0; k * (5*k-3)/2 <= limit; ++k) include(k*(5*k-3)/2);
    for (int k = 1; k * (5*k+3)/2 <= limit; ++k) include(k*(5*k+3)/2);
    const std::vector<int> expected = {1,3,4,7,10,11,14,18,23,26,27,44,51,53,65,68,77,80,92,125,143,170,179,182,185,191,206,296,362,383,425,437,674,1340,1622,2273,2558,3167,5591};
    std::vector<int> singles;
    for (int n = 1; n <= limit; ++n) {
        uint64_t bit = uint64_t(1) << (n%64);
        assert(one[n/64] & bit);
        if (!(two[n/64] & bit)) singles.push_back(n);
    }
    assert(singles == expected);
    std::printf("1..%d verified. %zu singletons; largest %d.\n",limit,singles.size(),singles.back());
}
