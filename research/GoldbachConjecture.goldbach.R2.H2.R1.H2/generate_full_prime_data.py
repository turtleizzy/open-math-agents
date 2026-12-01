"""Generate separate Lean modules that certify a prime/logarithm word through one million."""
from argparse import ArgumentParser
from pathlib import Path

from generate_packed_primes import BLOCK, DIGIT_BITS, TAG_BASE, composite_bits, prime_flags

N = 1_000_000
MODULES = 32
HEADER = """set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
"""

def first(imports, description):
    return [*(f'import {i}' for i in imports),'',f'/-! {description} -/','namespace GoldbachFinite',HEADER]

def finish(path, entries):
    path.write_text('\n'.join([*entries,'end GoldbachFinite','']) )

def generate_mask(folder, bits):
    lines=first(['PackedPrimes'],'Composite bitmap through one million, checked against the proved sieve.')
    width=8192
    def parts(lo,hi):
        name=f'word{lo}_{hi}'
        if hi-lo==1:
            num = (bits >> (lo*width)) % (1<<width)
            expr=hex(num)
        else:
            mid=(lo+hi)//2
            left,right=parts(lo,mid),parts(mid,hi)
            expr=f'{left} ||| ({right} <<< {(mid-lo)*width})'
        lines.append(f'private def {name} : ℕ := {expr}')
        return name
    top=parts(0,(bits.bit_length()+width-1)//width)
    lines.extend([f'def millionCompositeBits : ℕ := {top}',
                  f'theorem million_composite_bits_ok : sieve {N} = millionCompositeBits := by decide +kernel',
                  '#print axioms GoldbachFinite.million_composite_bits_ok'])
    finish(folder/'FullPrimeMask.lean',lines)

def generate_blocks(folder,bits,pieces,number,flags):
    lines=first(['FullPrimeMask'],f'Checked prime/logarithm digits ending at {pieces[-1][1]-1}.')
    def emit(lo,hi):
        name=f'word{lo}_{hi}'
        length=hi-lo
        if length<=BLOCK:
            tagword=0
            for p in reversed(range(lo,hi)):
                tag=(pow(p,16).bit_length()-1)*TAG_BASE+1 if flags[p] else 0
                tagword=(tagword << DIGIT_BITS) | tag
            lines.append(f'private def {name} : ℕ := {hex(tagword)}')
            local=(bits>>lo) % (1<<length)
            prop=(f'by\n  rw [pack_local_eq, show (millionCompositeBits >>> {lo}) % 2^{length} = {hex(local)} '
                  'by decide +kernel]\n  decide +kernel')
        else:
            mid=(lo+hi)//2
            left,right=emit(lo,mid),emit(mid,hi)
            lines.append(f'private def {name} : ℕ := mergeDigits {mid-lo} {left} {right}')
            prop=(f'merge_runs (bits:=millionCompositeBits) (lo:={lo}) (l:={mid-lo}) (m:={hi-mid}) '
                  f'(v:={left}) (w:={right}) {left}_ok {right}_ok')
        lines.append(f'private theorem {name}_ok : packRun millionCompositeBits {lo} {length} = {name} := {prop}')
        return name
    for low,high in pieces:
        top=emit(low,high)
        endpoint=high-1
        lines.extend([f'def segmentTo{endpoint} : ℕ := {top}',
                      f'theorem segmentTo{endpoint}_ok : packRun millionCompositeBits {low} {high-low} = '
                      f'segmentTo{endpoint} := {top}_ok'])
    finish(folder/f'PrimeSegments{number}.lean',lines)

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('directory',type=Path)
    p.add_argument('--mask-only',action='store_true')
    p.add_argument('--windows',type=Path,default=Path(__file__).with_name('full')/'windows.json')
    args=p.parse_args()
    args.directory.mkdir(parents=True,exist_ok=True)
    bits=composite_bits(N);generate_mask(args.directory,bits)
    if args.mask_only: return
    flags=prime_flags(N)
    import json
    shards=json.loads(args.windows.read_text())['shards']
    previous=-1
    for shard in shards:
        pieces=[]
        for endpoint in shard['endpoints']:
            if endpoint==previous:
                continue
            if endpoint<previous:
                raise ValueError('endpoints must increase')
            pieces.append((previous+1,endpoint+1))
            previous=endpoint
        if shard is shards[-1] and previous<N:
            pieces.append((previous+1,N+1))
        generate_blocks(args.directory,bits,pieces,shard['name'],flags)

if __name__=='__main__':
    main()
