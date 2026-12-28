import Dec28EBScale

namespace ThreeCubesResearch.QuadraticContact

local notation "v" => padicValRat 3
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

variable {p w x y D R T : ℚ} {i j k : ℤ}

theorem quadratic (a : E D k) (b : E T i) :
    E (2*D^2+3*D*T+9*T^2) (2*min k (1+i)) := by
  by_cases h : k≤1+i
  · have z := quad (((e3.mul b).div a).lower (j:=0) (by omega))
    refine (((a.pow 2).mul z).shift (by omega : _ = 2*min k (1+i))).ofEq ?_
    field_simp [a.ne]
    ring
  have g := (e2.mul (a.pow 2)).lower (j:=3+2*i) (by omega)
  have f := ((e3.mul a).mul b).lower (j:=3+2*i) (by omega)
  exact ((e9.mul (b.pow 2)).after (g.add f) (by omega)).shift (by omega)

theorem unit_D (a : E D k) (b : E T i) (g : E R 0) (kp : 0≤k) (ip : 0 ≤ i)
    (e : F R D T=0) : k=0 := by
  by_contra ne
  have d := a.high
  have t := b.high
  have r := g.high
  have k0 := (((d.pow 3).mul (t.pow 3))).lower (j:=2*min k (1+i)+1) (by omega)
  have k1 := ((((e21.high.mul (d.pow 2)).mul r).mul (t.pow 2))).lower (j:=2*min k (1+i)+1) (by omega)
  have k2 := (((e45.high.mul (d.pow 2)).mul (t.pow 4))).lower (j:=2*min k (1+i)+1) (by omega)
  have k3 := ((((e45.high.mul d).mul r).mul (t.pow 3))).lower (j:=2*min k (1+i)+1) (by omega)
  have k4 := (((e135.high.mul d).mul (t.pow 5))).lower (j:=2*min k (1+i)+1) (by omega)
  have k5 := (((e27.high.mul r).mul (t.pow 4))).lower (j:=2*min k (1+i)+1) (by omega)
  have k6 := ((e108.high.mul (t.pow 6))).lower (j:=2*min k (1+i)+1) (by omega)
  have h := (quadratic a b).mul (g.pow 2)
  have z := h.full (((((((k0.add k1).add k2).add k3).add k4).add k5).add k6).neg.ofEq (by unfold F at e;linear_combination -e))
  omega

private theorem htop (r : H R 0) (d : H D 0) (t : H T 0) (e : F R D T=0) :
    H (D^3*T^3+2*D^2*R^2) 1 := by
  have k0 := ((((e21.high.mul (d.pow 2)).mul r).mul (t.pow 2))).lower (j:=1) (by omega)
  have k1 := (((e45.high.mul (d.pow 2)).mul (t.pow 4))).lower (j:=1) (by omega)
  have k2 := ((((e3.high.mul d).mul (r.pow 2)).mul t)).lower (j:=1) (by omega)
  have k3 := ((((e45.high.mul d).mul r).mul (t.pow 3))).lower (j:=1) (by omega)
  have k4 := (((e135.high.mul d).mul (t.pow 5))).lower (j:=1) (by omega)
  have k5 := (((e9.high.mul (r.pow 2)).mul (t.pow 2))).lower (j:=1) (by omega)
  have k6 := (((e27.high.mul r).mul (t.pow 4))).lower (j:=1) (by omega)
  have k7 := ((e108.high.mul (t.pow 6))).lower (j:=1) (by omega)
  exact (((((((k0.add k1).add k2).add k3).add k4).add k5).add k6).add k7).neg.ofEq (by unfold F at e;linear_combination -e)

theorem unit_line (a : E p 0) (b : E (p^3-1) 0) (z : H T 0)
    (e : F (p^3) (p^3-1) T=0) : H (T-1) 1 := by
  have d := b.high
  have t := z
  have r : H (p^3) 0 := (a.pow 3).high
  have u := (unitPlus a b).2
  have m : H (p^3-1-1) 1 := ((u.lower (j:=1) (by decide)).sub e3.high).ofEq (by ring)
  have w : H ((p^3)^2-1) 1 := ((u.lower (j:=1) (by decide)).mul d).ofEq (by ring)
  have y := htop r d t e
  have q : H ((p^3-1)*T^3+2*(p^3)^2) 1 := ((y.div (b.pow 2))).ofEq (by field_simp [b.ne])
  have g : H (T^3-1) 1 :=
    (((q.sub (m.mul (t.pow 3))).sub (e2.high.mul w)).sub e3.high).ofEq (by ring)
  exact (show H ((T-1)^3) 1 from
    (g.sub ((e3.high.mul z).mul (z.sub e1.high))).ofEq (by ring)).root

#print axioms unit_D
#print axioms unit_line

end ThreeCubesResearch.QuadraticContact
