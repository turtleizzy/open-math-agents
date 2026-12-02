"""Compare the two coordinate tests, including zero cubic symbols at 19."""
from collections import Counter
from itertools import product


def frobenius(x, y, z):
    p = 19
    if (x+y) % p == 0:
        return None
    inv = pow(x+y,-1,p)
    r,v = x*inv % p,z*inv % p
    b = (2*r-1)*pow(3,-1,p) % p
    # t³ = −v*t−b.
    def multiply(u,w):
        coeff = [0]*5
        for i,j in product(range(3),repeat=2):
            coeff[i+j] += u[i]*w[j]
        for i in (4,3):
            coeff[i-3] -= b*coeff[i]
            coeff[i-2] -= v*coeff[i]
        return tuple(a % p for a in coeff[:3])

    def exp19(t):
        t2 = multiply(t,t)
        t4 = multiply(t2,t2)
        t8 = multiply(t4,t4)
        t16 = multiply(t8,t8)
        return multiply(multiply(t16,t2),t)

    def sub(u,w):
        return tuple(a-b for a,b in zip(u,w))

    t = (0,1,0)
    s = exp19(t)
    u = exp19(s)
    g = multiply(sub(t,s),multiply(sub(s,u),sub(u,t)))
    assert g in ((0,0,0),(1,0,0),(18,0,0))
    return (g[0]+1)%19-1


def main():
    signs = {xyz:frobenius(*xyz) for xyz in product(range(19),repeat=3)
             if any(xyz) and sum(k**3 for k in xyz) % 19 == 0}
    table = Counter()
    same_flex = set()
    for parity in ((0,1,1),(1,0,1),(1,1,0)):
        for nine in product((2,5,8),repeat=3):
            if (sum(x**3 for x in nine)-114) % 27:
                continue
            for nineteen in signs:
                ring,book = True,True
                for x,y,z in ((0,1,2),(1,2,0),(2,0,1)):
                    a,b,c = (nineteen[i] for i in (x,y,z))
                    f2 = parity[y]-parity[x]
                    diff = (nine[x]-nine[y])//3
                    if f2 and (a+b)%19:
                        ring &= (f2-diff-signs[a,b,c])%3 == 0
                    first,second = (7*a+11*b)%19,(11*a+7*b)%19
                    if first and second:
                        chi = {1:0,7:1,11:-1}[pow(first*pow(second,-1,19),6,19)]
                        book &= (diff-f2+chi)%3 == 0
                table[ring,book] += 1
                if parity==(1,1,0) and nineteen[2]==0 and sum(nineteen)%19==0 and book:
                    same_flex.add((nine,nineteen))
    assert table == {(False,False):8748, (True,True):4374}
    expected = {((r,r,-2*r%9),(a,-a%19,0)) for r in (2,5,8) for a in range(1,19)}
    assert same_flex==expected and len(same_flex)==54
    print(table)
    print('Booker–Sutherland admits exactly 54 classes with z even and (x,y,z)=(a,-a,0) mod 19.')


if __name__ == '__main__':
    main()
