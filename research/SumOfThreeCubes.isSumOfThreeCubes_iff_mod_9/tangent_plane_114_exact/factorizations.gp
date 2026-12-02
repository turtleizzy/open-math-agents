store=Map();

factored(nf, element) = {
  my(factors);
  if(mapisdefined(store, element, &factors), return(factors));
  factors = idealfactor(nf, element);
  for(j=1, matsize(factors)[1],
    if(!isprime(factors[j,1].p), error("composite rational prime in a factorization"));
  );
  mapput(store, element, factors);
  factors;
};

verify(nf, product, target) = {
  my(valuations=Map(), factors, prime, exponent, keys, actual);
  for(i=1, matsize(product)[1],
    factors = factored(nf, product[i,1]);
    for(j=1, matsize(factors)[1],
      prime = factors[j,1];
      if(!mapisdefined(valuations, prime, &exponent), exponent=0);
      mapput(valuations, prime, exponent+product[i,2]*factors[j,2]);
    );
  );
  actual=idealhnf(nf,1);
  keys=Vec(valuations);
  for(i=1, #keys,
    mapisdefined(valuations, keys[i], &exponent);
    if(exponent, actual=idealmul(nf, actual, idealpow(nf,keys[i],exponent)));
  );
  if(actual!=idealhnf(nf,target), error("compact principal ideal mismatch"));
  print("Exact ideal identity passed, primes checked ", #keys);
};
