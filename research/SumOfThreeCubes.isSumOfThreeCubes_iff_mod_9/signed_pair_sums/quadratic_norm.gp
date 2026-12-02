\\ Solve an integral norm equation by quadratic ideal descent.
default(nbthreads, 1);

class_roots(class_exp, order) = {
  my(g = gcd(3, order));
  if (class_exp % g, return([]));
  my(period = order / g);
  my(base = if(period == 1, 0, lift(Mod(-class_exp/g, period) / Mod(3/g, period))));
  vector(g, i, base + (i-1)*period)
};

locally_possible(form, rhs, p, modulus) = {
  if (rhs % p^3 == 0, return(1));
  my(orbit = vector(modulus));
  my(a = polcoef(form,3), b = polcoef(form,2), c = polcoef(form,1), d = polcoef(form,0));
  for (u=1, modulus-1, if(u % p, orbit[1+(rhs*u^3)%modulus]=1));
  for (t=0, modulus-1, if(orbit[1+(((a*t+b)*t+c)*t+d)%modulus], return(1)));
  forstep (t=0, modulus-1, p, if(orbit[1+(((d*t+c)*t+b)*t+a)%modulus], return(1)));
  0
};

linear_coefficient(beta, first, second, u, v) =
  polcoef(lift(beta*(u*first+v*second)^3), 1, y);

element_bits(v) = {
  my(poly = lift(v), result = 1);
  for (i=0,1,
    my(c = polcoef(poly,i,y));
    if(c, result=max(result,max(exponent(abs(numerator(c))),exponent(denominator(c)))))
  );
  result
};

real_reduce(beta, first, second, D) = {
  my(bits = vecmax([element_bits(beta),element_bits(first),element_bits(second),exponent(D)]));
  localbitprec(128+12*bits);
  my(root = sqrt(D*1.));
  my(emb = (v,r)->polcoef(lift(v),0,y)+r*polcoef(lift(v),1,y));
  my(b = [emb(beta,root),emb(beta,-root)]);
  my(E = [emb(first,root),emb(second,root);emb(first,-root),emb(second,-root)]);
  my(weights = matdiagonal(vector(2,i,abs(b[i])^(2/3))));
  my(trans = qflllgram(E~*weights*E));
  if (abs(matdet(trans))!=1,error("non-unimodular quadratic lattice basis"));
  trans
};

solve_form(field, beta, ideal, target_coeff, radicand, c, visit) = {
  my(basis = idealinv(field, ideal));
  my(first = nfbasistoalg(field,basis[,1]), second = nfbasistoalg(field,basis[,2]));
  my(transform);
  if (field.disc < 0,
    my(cross = norm(first+second)-norm(first)-norm(second));
    transform = qflllgram([2*norm(first),cross;cross,2*norm(second)]),
    transform = real_reduce(beta,first,second,radicand)
  );
  if (abs(matdet(transform))!=1, error("basis reduction changed the lattice"));
  basis = basis*transform;
  first = nfbasistoalg(field,basis[,1]); second = nfbasistoalg(field,basis[,2]);
  my(shifts = 0);
  while (linear_coefficient(beta,first,second,1,0) == 0,
    first += second;
    if (shifts++ > 3, error("zero cubic form"))
  );
  my(a = linear_coefficient(beta,first,second,1,0));
  my(b = linear_coefficient(beta,first,second,0,1));
  my(plus = linear_coefficient(beta,first,second,1,1));
  my(minus = linear_coefficient(beta,first,second,1,-1));
  my(form = a*x^3 + ((plus-minus)/2-b)*x^2 + ((plus+minus)/2-a)*x + b);
  my(den = denominator(content(form)), rhs = target_coeff*den);
  form *= den;
  my(common = content(form));
  if (rhs % common, return(0));
  form /= common; rhs /= common;
  if (!poldisc(form), error("singular binary cubic"));

  my(moduli = [4,8,16,32,9,27,81,7,13,19,31,37,43,49,61,67,73,79,97,121]);
  for (i=1, #moduli,
    my(q = moduli[i], p = factor(q)[1,1]);
    if (!locally_possible(form,rhs,p,q), return(0))
  );
  my(extra = Set(concat(factor(abs(rhs))[,1]~,factor(abs(2*radicand*target_coeff))[,1]~)));
  for (i=1, #extra,
    my(p = extra[i]);
    if (p<5000 && !locally_possible(form,rhs,p,p), return(0))
  );

  my(solutions = thue(thueinit(form,1),rhs));
  for (i=1, #solutions,
    my(u = solutions[i][1], v = solutions[i][2]);
    my(alpha = lift(beta*(u*first+v*second)^3));
    if (polcoef(alpha,1,y) != target_coeff, error("coefficient mismatch"));
    my(Y = polcoef(alpha,0,y), z3 = (Y^2-radicand*target_coeff^2)/c, z = 0);
    if (denominator(Y)!=1 || denominator(z3)!=1, next);
    if (z3 && !ispower(abs(z3),3,&z), next);
    visit(Y, z*sign(z3))
  );
  1
};

ideal_parts(field, support, coeff, const_coeff) = {
  my(candidates = [matid(2)]);
  for (i=1, #support,
    my(q = support[i], above = idealprimedec(field,q));
    my(e = valuation(const_coeff,q)%3, options = List());
    if (#above == 1,
      listput(options, idealpow(field,above[1],(above[1].f*e)%3)),
      for (j=0, 2,
        my(k = (e-j)%3);
        if (j && k && (2*coeff)%q != 0, next);
        listput(options, idealmul(field,idealpow(field,above[1],j),idealpow(field,above[2],k)))
      )
    );
    my(extended = List());
    for (j=1,#candidates, for (k=1,#options, listput(extended,idealmul(field,candidates[j],options[k]))));
    candidates = Vec(extended)
  );
  candidates
};

\\ In the split algebra, use Y-t=J1*u^3, Y+t=J2*v^3.
solve_split_norm(t,c,visit) = {
  visit(t,0); visit(-t,0);
  my(parts = [[1,1]], support = factor(abs(2*t*c))[,1]);
  for (i=1,#support,
    my(p = support[i], exponent = valuation(c,p), more = List());
    for (h=1,#parts, for (j=0,2,
      my(k = (exponent-j)%3);
      if (j && k && (2*t)%p != 0, next);
      listput(more,[parts[h][1]*p^j,parts[h][2]*p^k])
    ));
    parts = Vec(more)
  );
  my(solved = 0);
  for (h=1,#parts,
    my(J1 = parts[h][1], J2 = parts[h][2], g = gcd(J1,J2));
    if ((2*t)%g, next);
    my(form = (J2*x^3-J1)/g, rhs = 2*t/g);
    my(solutions = thue(thueinit(form,1),rhs));
    solved++;
    for (i=1,#solutions,
      my(Y = J1*solutions[i][2]^3+t, z3 = (Y^2-t^2)/c, z = 0);
      if (denominator(z3)!=1 || !z3, next);
      if (ispower(abs(z3),3,&z), visit(Y,sign(z3)*z))
    )
  );
  [1,#parts,solved]
};

\\ Enumerate (Y,z) for Y^2-L=c*z^3. The callback receives integers.
solve_quadratic_norm(L,c,visit) = {
  if (!L || !c, error("degenerate norm equation"));
  my(D = core(L), t = sqrtint(L/D));
  if (D*t^2!=L, error("inconsistent quadratic squarefree part"));
  if (D==1, return(solve_split_norm(t,c,visit)));
  my(field = bnfinit(y^2-D,1));
  if (!bnfcertify(field), error("uncertified class or unit data"));
  my(parts = ideal_parts(field,factor(abs(2*t*D*c))[,1],t,c));
  my(units = [1]);
  if (field.tu[1]%3==0, units = [1,field.tu[2],field.tu[2]^2]);
  for (i=1,#field.fu, units = concat([units,units*field.fu[i],units/field.fu[i]]));

  my(forms_solved = 0);
  for (i=1, #parts,
    my(J = parts[i], cls = bnfisprincipal(field,J,0), roots = [matid(2)]);
    for (j=1, #cls,
      my(exps = class_roots(cls[j],field.cyc[j]), extended = List());
      for (k=1,#roots, for (h=1,#exps,
        listput(extended,idealmul(field,roots[k],idealpow(field,field.gen[j],exps[h],1)))
      ));
      roots = Vec(extended)
    );
    for (j=1, #roots,
      my(I = idealred(field,roots[j]));
      my(principal = idealmul(field,J,idealpow(field,I,3)), gen = bnfisprincipal(field,principal,3));
      if (gen[1] != vector(#cls,k,0)~, error("incorrect ideal class root"));
      my(beta = nfbasistoalg(field,gen[2]));
      for (h=1,#units, forms_solved += solve_form(field,beta*units[h],I,t,D,c,visit))
    )
  );
  [D,#parts,forms_solved]
};
