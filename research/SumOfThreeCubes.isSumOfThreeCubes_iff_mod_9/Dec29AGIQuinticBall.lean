import Dec29AGIQuintic

namespace ThreeCubesResearch.AGI.Quintic.Ball

set_option maxHeartbeats 1500000

theorem minus (w k : ℤ) :
    A (-1+9*w) (3*k) = 3*(9*w*k-12*w+5*k+7) +
      81*(972*k*w^4 - 2943*k*w^3 + 702*k*w^2 - 5*k -
           324*w^4 + 1620*w^3 - 2226*w^2 + 440*w - 23) := by
  unfold A
  ring

theorem plus (w k : ℤ) :
    A (1+9*w) (3*k) =
      729*(-36*w^4 + 148*w^3 - 138*w^2 - 36*w - 2) +
      2187*k*w*(9*w+1)*(4*w^2-9*w-3) := by
  unfold A
  ring

theorem first (x t : ℤ) : A x t = 2*B x t - 3*D x t := by
  unfold A B D
  ring

theorem third (x t : ℤ) :
    C x t = 2*B x t - 81*x*(x^2-26*x-2) := by
  unfold C B
  ring

theorem mark (w u : ℤ) :
    A (-1+9*w) (3*(1+3*u)) =
      5*(3*(1+3*u)+4) - (-1+9*w) +
      81*(w*u + 972*(1+3*u)*w^4 - 2943*(1+3*u)*w^3 +
        702*(1+3*u)*w^2 - 5*(1+3*u) - 324*w^4 +
        1620*w^3 - 2226*w^2 + 440*w - 23) := by
  rw [minus]
  ring

#print axioms minus
#print axioms plus
#print axioms first
#print axioms third
#print axioms mark

end ThreeCubesResearch.AGI.Quintic.Ball
