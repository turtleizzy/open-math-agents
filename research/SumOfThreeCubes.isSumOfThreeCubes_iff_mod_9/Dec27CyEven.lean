import Dec27CyRead

/-! The second difference has an explicit pure cubic norm expression. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

def add (A U : Vec ℤ) := Vec.mk (A.r+U.r) (A.s+U.s) (A.t+U.t)
def sub (A U : Vec ℤ) := Vec.mk (A.r-U.r) (A.s-U.s) (A.t-U.t)

theorem prod_even (n : ℤ) (A B C U V W : Vec ℤ) :
    add (triple n (add A U) (add B V) (add C W))
        (triple n (sub A U) (sub B V) (sub C W)) =
    sc 2 (add (triple n A B C) (mixed n A B C U V W)) := by
  apply Vec.ext <;> simp only [triple,sc,add,sub,mixed,plus3,mul] <;> ring

theorem norm_even (n k : ℤ) (A U : Vec ℤ) :
    k*(N n (add A U)+N n (sub A U)-2*N n A)=6*(polar n k A U).r := by
  simp only [polar,sc,mul,adj,N,add,sub]
  ring

def middle (n a b : ℤ) (A B C U V W : Vec ℤ) :=
  midway n (3*a*b^2) (3*a^2*b) 1 A B C U V W - 6*a*b*(mixed n A B C U V W).r

theorem defect_even (n a b : ℤ) (A B C U V W : Vec ℤ) :
    defect n a b (add A U) (add B V) (add C W) +
      defect n a b (sub A U) (sub B V) (sub C W) - 2*defect n a b A B C =
    2*middle n a b A B C U V W := by
  have h := congrArg Vec.r (prod_even n A B C U V W)
  simp only [sc,add] at h
  unfold defect middle midway
  simp only [add] at *
  have ea := norm_even n (3*a*b^2) A U
  have eb := norm_even n (3*a^2*b) B V
  have ec := norm_even n 1 C W
  simp only [add] at ea eb ec
  linear_combination ea+eb+ec-6*a*b*h

#print axioms defect_even

end
end ThreeCubesResearch.CycleMatrix
