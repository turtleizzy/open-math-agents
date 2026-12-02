"""Check the orientation at 2 and the three-root residue at 103."""
from itertools import product


def orientation(a, b):
    def add(x, y):
        return tuple((i+j)%4 for i,j in zip(x,y))

    def sub(x, y):
        return tuple((i-j)%4 for i,j in zip(x,y))

    def multiply(x, y):
        coefficients = [0]*5
        for i,j in product(range(3),repeat=2):
            coefficients[i+j] += x[i]*y[j]
        for i in (4,3):
            coefficients[i-3] -= b*coefficients[i]
            coefficients[i-2] -= a*coefficients[i]
        return tuple(k%4 for k in coefficients[:3])

    def evaluate(polynomial, point):
        value = (0,0,0)
        for k in reversed(polynomial):
            value = add(multiply(value,point),(k,0,0))
        return value

    t = (0,1,0)
    conjugates = [s for s in product(range(4),repeat=3)
                  if tuple(k%2 for k in s)==(0,0,1)
                  and evaluate((b,a,0,1),s)==(0,0,0)]
    assert len(conjugates)==1
    s = conjugates[0]
    u = evaluate(s,s)
    return multiply(sub(t,s),multiply(sub(s,u),sub(u,t)))


for a,b in product((1,3),repeat=2):
    assert orientation(a,b)==(-b%4,0,0)

p,x,y,z = 103,1,49,51
d = -53
assert (x+y-d)%p==0 and (x**3+y**3+z**3-114)%p==0
roots = [t for t in range(p) if (t**3+d*z*t+d*d*(x-y)*pow(3,-1,p))%p==0]
assert roots==[44,63,99]
print('oriented Vandermonde equals −b mod 4 in all four cases')
print('all roots at 103:',roots)
