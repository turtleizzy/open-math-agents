import Dec27IDTotalDen

/-! An integer linear map on a radial plane that deletes an arbitrary divisor
of the common denominator while preserving both sums exactly. -/
namespace ThreeCubesResearch.ID.TotalDen

open RyleySquareDenominator

def plane (d x y z : ℚ) : Prop := d^2*(2*(x+y+z)-d*(y-x))=-(x+y)

def imagePlane (d a b c : ℚ) : Prop :=
  2*d*(a+b+c)=b-a-d^3*(a+b)

def first (d x y z : ℚ) := x+y+z-d*(y+z)
def second (d x y z : ℚ) := x+y+z+d*(x+z)
def third (d x y z : ℚ) := d*(y-x)-(x+y+z)

theorem linear (d x y z : ℚ) :
    let a := first d x y z
    let b := second d x y z
    let c := third d x y z
    (a+b+c=x+y+z) ∧ b+c=d*(y+z) ∧ a+c=(-d)*(x+z) ∧
    a^3+b^3+c^3-(x^3+y^3+z^3) =
      3*(y+z)*(x+z)*(d^2*(2*(x+y+z)-d*(y-x))+(x+y)) := by
  dsimp [first,second,third]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem swap (d x y z : ℚ) (hd : d≠0) (hp : plane d x y z) :
    let a := first d x y z
    let b := second d x y z
    let c := third d x y z
    imagePlane d a b c ∧ first (1/d) a b c=x ∧ second (1/d) a b c=y ∧
      third (1/d) a b c=z := by
  dsimp [imagePlane,first,second,third]
  unfold plane at hp
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination d*hp
  all_goals field_simp; ring

theorem transfer {d : ℕ} {n : ℤ} {x y z : ℚ} (he : x^3+y^3+z^3=n)
    (hp : plane d x y z) :
    let a := first d x y z
    let b := second d x y z
    let c := third d x y z
    (a+b+c=x+y+z) ∧ (a^3+b^3+c^3=n) ∧
    commonDen a b c = commonDen x y z / (commonDen x y z).gcd d := by
  obtain ⟨hs,h1,h2,hf⟩ := linear d x y z
  unfold plane at hp
  rw [hp] at hf
  have hq : (first d x y z)^3+(second d x y z)^3+(third d x y z)^3=n := by
    linear_combination he + hf
  exact ⟨hs,hq,exact_denominator d he hq h1 h2⟩

theorem terminal {d : ℕ} {n : ℤ} {x y z : ℚ} (he : x^3+y^3+z^3=n)
    (hp : plane d x y z) (hd : commonDen x y z ∣ d) :
    ∃ a b c : ℤ, (a:ℚ)+(b:ℚ)+(c:ℚ)=x+y+z ∧ a^3+b^3+c^3=n := by
  obtain ⟨hs,hq,hm⟩ := transfer he hp
  have hm' : 0 < commonDen x y z :=
    Nat.lcm_pos x.den_pos (Nat.lcm_pos y.den_pos z.den_pos)
  rw [Nat.gcd_eq_left hd,Nat.div_self hm'] at hm
  obtain ⟨a,b,c,ha,hb,hc⟩ := (denominator _ _ _ 1).mp (dvd_of_eq hm)
  norm_num at ha hb hc
  rw [ha,hb,hc] at hs hq
  exact ⟨a,b,c,hs,by exact_mod_cast hq⟩

#print axioms linear
#print axioms swap
#print axioms transfer
#print axioms terminal
end ThreeCubesResearch.ID.TotalDen
