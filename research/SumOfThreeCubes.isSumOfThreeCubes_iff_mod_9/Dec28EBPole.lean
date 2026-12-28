import Dec28EBRaw

namespace ThreeCubesResearch.QuadraticContact

local notation "v" => padicValRat 3
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

variable {p w x y D R T : ℚ} {i j k : ℤ}

theorem low_T (r : H R 0) (d : H D 0) (e : F R D T=0) (t : H T i) (a : E T i)
    (g : i ≤ -2) : False := by
  have k0 := (((d.pow 3).mul (t.pow 3))).lower (j:=4+6*i) (by omega)
  have k1 := (((e2.high.mul (d.pow 2)).mul (r.pow 2))).lower (j:=4+6*i) (by omega)
  have k2 := ((((e21.high.mul (d.pow 2)).mul r).mul (t.pow 2))).lower (j:=4+6*i) (by omega)
  have k3 := (((e45.high.mul (d.pow 2)).mul (t.pow 4))).lower (j:=4+6*i) (by omega)
  have k4 := ((((e3.high.mul d).mul (r.pow 2)).mul t)).lower (j:=4+6*i) (by omega)
  have k5 := ((((e45.high.mul d).mul r).mul (t.pow 3))).lower (j:=4+6*i) (by omega)
  have k6 := (((e135.high.mul d).mul (t.pow 5))).lower (j:=4+6*i) (by omega)
  have k7 := (((e9.high.mul (r.pow 2)).mul (t.pow 2))).lower (j:=4+6*i) (by omega)
  have k8 := (((e27.high.mul r).mul (t.pow 4))).lower (j:=4+6*i) (by omega)
  have main := e108.mul (a.pow 6)
  have k := main.full (((((((((k0.add k1).add k2).add k3).add k4).add k5).add k6).add k7).add k8).neg.ofEq (by unfold F at e;linear_combination -e))
  omega

theorem edge_T (r : H R 0) (d : H D 0) (e : F R D T=0) (a : E T (-1)) : False := by
  have t := a.high
  have k0 := (((e2.high.mul (d.pow 2)).mul (r.pow 2))).lower (j:=-1) (by omega)
  have k1 := ((((e21.high.mul (d.pow 2)).mul r).mul (t.pow 2))).lower (j:=-1) (by omega)
  have k2 := ((((e3.high.mul d).mul (r.pow 2)).mul t)).lower (j:=-1) (by omega)
  have k3 := ((((e45.high.mul d).mul r).mul (t.pow 3))).lower (j:=-1) (by omega)
  have k4 := (((e9.high.mul (r.pow 2)).mul (t.pow 2))).lower (j:=-1) (by omega)
  have k5 := (((e27.high.mul r).mul (t.pow 4))).lower (j:=-1) (by omega)
  have q := e3.mul a
  apply pole_barrier d q
  have high := (e27.high.mul (((((k0.add k1).add k2).add k3).add k4).add k5)).neg
  have f : H ((D^3+15*D^2*(3*T)+15*D*(3*T)^2+4*(3*T)^3)*(3*T)^3) 2 :=
    high.ofEq (by unfold F at e; linear_combination -27*e)
  have h := f.div (q.pow 3)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 3 q.ne)] at h
  exact h

theorem integral_T (r : H R 0) (d : H D 0) (e : F R D T=0) (a : E T i) : 0 ≤ i := by
  by_contra! h
  by_cases g : i ≤ -2
  · exact low_T r d e a.high a g
  exact edge_T r d e (a.shift (by omega))

#print axioms integral_T

end ThreeCubesResearch.QuadraticContact
