import InteriorPrimeLucas

/-! A small Lucas certificate for the prime in the second family. -/
namespace ThreeCubesResearch.Compress

open InteriorPrimeLucas

private theorem p2 : Nat.Prime 2 := by decide
private theorem p3 : Nat.Prime 3 := by decide
private theorem p5 : Nat.Prime 5 := by decide
private theorem p7 : Nat.Prime 7 := by decide
private theorem p11 : Nat.Prime 11 := by decide
private theorem p29 : Nat.Prime 29 := by decide
private theorem p31 : Nat.Prime 31 := by decide
private theorem p317 : Nat.Prime 317 := by norm_num

private theorem p25579 : Nat.Prime 25579 :=
  certify 25579 2 26 [2,3,3,7,7,29] (by decide) (by decide)
    (by simp [p2,p3,p7,p29]) (by decide) (by decide)

private theorem p43649 : Nat.Prime 43649 :=
  certify 43649 3 26 [2,2,2,2,2,2,2,11,31] (by decide) (by decide)
    (by simp [p2,p11,p31]) (by decide) (by decide)

private theorem p16217087 : Nat.Prime 16217087 :=
  certify 16217087 5 26 [2,317,25579] (by decide) (by decide)
    (by simp [p2,p317,p25579]) (by decide) (by decide)

private theorem p7333033 : Nat.Prime 7333033 :=
  certify 7333033 5 26 [2,2,2,3,7,43649] (by decide) (by decide)
    (by simp [p2,p3,p7,p43649]) (by decide) (by decide)

theorem big_prime : Nat.Prime 3567613024046131 :=
  certify 3567613024046131 2 53 [2,3,5,16217087,7333033] (by decide) (by decide)
    (by simp [p2,p3,p5,p16217087,p7333033]) (by decide +kernel) (by decide +kernel)

#print axioms big_prime

end ThreeCubesResearch.Compress
