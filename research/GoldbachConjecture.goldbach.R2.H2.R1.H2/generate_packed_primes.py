"""Write fixed-width prime-tag blocks for independent validation by Lean's kernel."""
from argparse import ArgumentParser
from math import isqrt
from pathlib import Path

TAG_BASE = 2097152
DIGIT_BITS = 52
BLOCK = 320

def prime_flags(limit):
    flags = bytearray([1]) * (limit+1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    return flags

def composite_bits(limit):
    mask = 0
    for d in range(2,isqrt(limit)+1):
        repeats = 1 << (limit//d).bit_length()
        row = ((1 << (d*repeats))-1) // ((1 << d)-1)
        mask |= row << (2*d)
    return mask

def write(limit, output):
    prime = prime_flags(limit)
    bits = composite_bits(limit)
    lines = [
        'import PackedPrimes',
        '',
        '/-! A packed table of prime logarithm tags. Each numeral below is checked',
        'against the proved prime sieve, and adjacent blocks are joined by shifts.',
        'Regenerate with generate_packed_primes.py. -/',
        'namespace GoldbachFinite',
        'set_option maxRecDepth 20000',
        'set_option maxHeartbeats 0',
        'set_option Elab.async false',
        '',
        f'private def checkedBits : ℕ := {hex(bits)}',
        f'private theorem bits_ok : sieve {limit} = checkedBits := by decide +kernel',
    ]
    def emit(lo, high):
        length = high-lo
        name = f'b{lo}_{high}'
        if length <= BLOCK:
            z = 0
            for p in reversed(range(lo,high)):
                t = ((p**16).bit_length()-1)*TAG_BASE+1 if prime[p] else 0
                z = (z << DIGIT_BITS) | t
            lines.append(f'private def {name} : ℕ := {hex(z)}')
            local = (bits >> lo) % (1<<length)
            proof = (f'by\n  rw [pack_local_eq, show (checkedBits >>> {lo}) % 2^{length} = {hex(local)} '
                     'by decide +kernel]\n  decide +kernel')
        else:
            mid = (lo+high)//2
            left=emit(lo,mid)
            right=emit(mid,high)
            lines.append(f'private def {name} : ℕ := mergeDigits {mid-lo} {left} {right}')
            proof = (f'merge_runs (bits:=checkedBits) (lo:={lo}) (l:={mid-lo}) (m:={high-mid}) '
                     f'(v:={left}) (w:={right}) {left}_ok {right}_ok')
        lines.append(f'private theorem {name}_ok : packRun checkedBits {lo} {length} = {name} := {proof}')
        return name
    top=emit(0,limit+1)
    lines.extend(['',f'def packed{limit} : ℕ := {top}',
                  f'theorem packed{limit}_ok : packRun (sieve {limit}) 0 ({limit}+1) = packed{limit} := by',
                  f'  rw [bits_ok]; exact {top}_ok',
                  f'#print axioms GoldbachFinite.packed{limit}_ok',
                  'end GoldbachFinite'])
    output.write_text('\n'.join(lines)+'\n')

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--limit',type=int,default=51000)
    parser.add_argument('--output',type=Path,default=Path(__file__).with_name('PackedPrimeData.lean'))
    args=parser.parse_args()
    if not 2 <= args.limit <= 1000000:
        parser.error('limit must be between 2 and 1000000')
    write(args.limit,args.output)
