read("quadratic_norm.gp");

recover_pair(Y, z, d, n) = {
  if (Y % (3*d), return());
  my(difference = Y/(3*d));
  if ((d+difference)%2, return());
  my(xx = (d+difference)/2, yy = (d-difference)/2);
  if (xx^3+yy^3+z^3 != n, error("recovered point fails the equation"));
  print(["hit",n,d,xx,yy,z])
};

solve_pair_sum(d,n) = {
  my(result = solve_quadratic_norm(3*d*(4*n-d^3),-12*d,(Y,z)->recover_pair(Y,z,d,n)));
  print(concat(["done",n,d],result))
};
