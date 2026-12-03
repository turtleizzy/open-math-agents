\\ Exact integral tangent switches, and an optional complete search of all repeated classes.
default(nbthreads, 1);
default(factor_proven, 1);

cube_content(v) = {
  if (!v, error("nonzero input required"));
  my(f = factor(abs(v)));
  prod(i = 1, matsize(f)[1], f[i,1]^floor(f[i,2]/3))
};

tangent_switches(n) = {
  if (!n, error("nonzero level required"));
  my(G = cube_content(n), out = List(), z);
  fordiv(3*abs(n)*G, d,
    forstep(s = -1, 1, 2,
      my(delta = s*d, m = n+delta);
      if (m%2 || !ispower(m/2, 3, &z) || !z || z^3 == n || z^3 == -n, next);
      my(v = z*(2*n-z^3));
      if (v%delta == 0, listput(out, [z,v/delta]))
    )
  );
  vecsort(Vec(out))
};

sum_two(n) = {
  if (!n, error("nonzero residual required"));
  my(out = List(), r);
  fordiv(abs(n), d,
    forstep(s = -1, 1, 2,
      my(h=s*d, k=4*n/h-h^2);
      if (k%3 || !issquare(k/3, &r) || (h-r)%2, next);
      listput(out, [(h+r)/2,(h-r)/2]);
      listput(out, [(h-r)/2,(h+r)/2])
    )
  );
  Set(Vec(out))
};

repeated_classes(n) = {
  if (!n, error("nonzero level required"));
  my(c=abs(n), G=cube_content(n), B=11*c^3, cap=min(1153*c^9,314928*c^8));
  my(ms=Map(), out=List());
  if (c==3,
    foreach([1,2,3], M, mapput(ms,M,1)),
    fordiv(G, g,
    for(t=1-B, B-1,
      my(d=abs(n/g^3-t^3));
      if (!d, next);
      my(M=d/cube_content(d)^3);
      if (M<cap, mapput(ms,M,1))
    ))
  );
  foreach(Vec(ms), M,
    my(raw=if(M==1, sum_two(n), thue(thueinit('x^3+M,1),n)));
    my(pairs=select(v->v[2]!=0,raw));
    if (#pairs>1, listput(out,[M,vecsort(pairs)]))
  );
  vecsort(Vec(out))
};

if (tangent_switches(3) != [[1,-5]], error("tangent at level 3"));
if (sum_two(3) != [], error("two cubes at level 3"));
if (repeated_classes(1) != [], error("all repeated classes at level 1"));
if (repeated_classes(3) != [[2,[[-5,4],[1,1]]],[3,[[0,1],[3,-2]]]], error("all repeated classes at level 3"));
print("Signed tangent, divisor and unconditional Thue controls passed.");
