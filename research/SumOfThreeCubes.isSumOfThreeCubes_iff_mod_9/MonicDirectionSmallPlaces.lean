import MonicDirectionThirteen

namespace ThreeCubesResearch.MonicDirectionSmallPlaces
open MonicDirectionThirteen

private def zeroRows : List (ℕ × ℕ × ℕ × ℕ) := [
  (5,2,1,2), (7,0,6,1), (11,2,7,4), (17,0,16,5),
  (19,0,8,6), (23,0,22,10), (29,3,1,10), (31,0,6,1),
  (37,12,33,10), (41,0,40,7), (43,1,9,2), (47,0,46,14),
  (53,2,24,23), (59,2,18,16), (61,0,14,28), (67,2,51,6),
  (71,0,70,24), (73,0,72,9), (79,0,24,14), (83,1,33,10),
  (89,0,88,39), (97,0,96,28), (101,2,19,9), (103,0,102,27),
  (107,5,38,34), (109,0,46,36), (113,0,112,11), (127,0,126,32),
  (131,1,77,43), (137,0,136,62), (139,0,43,52), (149,4,141,13),
  (151,0,33,52), (157,3,22,70), (163,3,26,61), (167,0,166,26),
  (173,2,124,86), (179,1,121,17), (181,0,49,29), (191,0,190,77),
  (193,0,192,89), (197,1,176,22), (199,0,93,27)]

private def zeroOK : ℕ × ℕ × ℕ × ℕ → Bool
  | (p,y,z,w) =>
    decide (w%p≠0 ∧ (y%p≠0 ∨ z%p≠0) ∧ (1+y)%p≠0 ∧ (2+4*y+3*z)%p≠0 ∧
      F (1:ℤ) y z%(p:ℤ)=0 ∧ (Q (1:ℤ) y z-w^2)%(p:ℤ)=0)

set_option maxRecDepth 10000 in
theorem zero_checks :
    (∀ p : Fin 201, p.val.Prime → 5≤p.val → p.val≠13 → p.val∈zeroRows.map Prod.fst) ∧
    zeroRows.all zeroOK = true := by decide +kernel

private def evenRows : List (ℕ × ℕ × ℕ × ℕ) := [
  (2,6,13,13), (6,2,31,31), (10,14,25,25), (14,10,11,11),
  (18,6,5,5), (22,2,23,23), (26,14,17,17), (30,10,3,3),
  (34,6,29,29), (38,2,15,15), (42,6,5,13), (46,10,27,27),
  (50,6,21,21), (54,2,7,7), (58,14,1,1), (62,10,19,19)]

private def evenOK : ℕ × ℕ × ℕ × ℕ → Bool
  | (n,x,y,z) =>
    decide (x%2=0 ∧ y%2=1 ∧ z%2=1 ∧ F (x:ℤ) y z%64=(n:ℤ) ∧ Q (x:ℤ) y z%128=16)

theorem even_checks :
    (∀ n : Fin 64, n.val%4=2 → n.val∈evenRows.map Prod.fst) ∧
    evenRows.all evenOK = true := by decide +kernel

theorem four_chart (t w : ℤ) :
    F (-72*t+10*w) (57*t-8*w) (-33*t+4*w) =
     4*(-55998*t^3+22653*t^2*w-3060*t*w^2+138*w^3) ∧
    Q (-72*t+10*w) (57*t-8*w) (-33*t+4*w)=(72*t-10*w)^2 := by
  unfold F Q
  constructor <;> ring

theorem thirteen_chart (v w : ℤ) :
    F 1 (-1+169*v) (13*w) =
      169*(3*v-507*v^2+28561*v^3+13*w^3) ∧
    Q 1 (-1+169*v) (13*w) =
      169*(8*v+w^2-1183*v^2-78*v*w) := by
  unfold F Q
  constructor <;> ring

#print axioms zero_checks
#print axioms even_checks
#print axioms four_chart
#print axioms thirteen_chart

end ThreeCubesResearch.MonicDirectionSmallPlaces
