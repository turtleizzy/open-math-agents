import Dec28EBAxis

namespace ThreeCubesResearch.QuadraticContact

local notation "v" => padicValRat 3
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

variable {p w x y D R T : ℚ} {i j k : ℤ}

set_option maxHeartbeats 700000 in
theorem shifted {S z : ℚ} (r : H S i) (b : H z j)
    (g : 2 ≤ i) (h : 1≤j) (f : F (S-1) (S-2) (z+1)=0) :
    H (2*S^2+154*z^3+9*z^2) (min (2*i) (min (3*j) (2*j+2))+1) := by
  have e24 : H 24 0 := by simpa using (integral 24)
  have e48 : H 48 0 := by simpa using (integral 48)
  have e13 : H 13 0 := by simpa using (integral 13)
  have e219 : H 219 0 := by simpa using (integral 219)
  have e291 : H 291 0 := by simpa using (integral 291)
  have e93 : H 93 0 := by simpa using (integral 93)
  have e522 : H 522 0 := by simpa using (integral 522)
  have e615 : H 615 0 := by simpa using (integral 615)
  have e213 : H 213 1 := by simpa using (H.intThree (a:=213) (by decide))
  have k0 := ((e2.high.mul (r.pow 4))).lower (j:=min (2*i) (min (3*j) (2*j+2))+1) (by omega)
  have k1 := (((e1.high.mul (r.pow 3)).mul (b.pow 3))).lower (j:=min (2*i) (min (3*j) (2*j+2))+1) (by omega)
  have k2 := (((e24.mul (r.pow 3)).mul (b.pow 2))).lower (j:=min (2*i) (min (3*j) (2*j+2))+1) (by omega)
  have k3 := (((e48.mul (r.pow 3)).mul b)).lower (j:=min (2*i) (min (3*j) (2*j+2))+1) (by omega)
  have k4 := ((e13.mul (r.pow 3))).lower (j:=min (2*i) (min (3*j) (2*j+2))+1) (by omega)
  have k5 := (((e45.high.mul (r.pow 2)).mul (b.pow 4))).lower (j:=min (2*i) (min (3*j) (2*j+2))+1) (by omega)
  have k6 := (((e219.mul (r.pow 2)).mul (b.pow 3))).lower (j:=min (2*i) (min (3*j) (2*j+2))+1) (by omega)
  have k7 := (((e291.mul (r.pow 2)).mul (b.pow 2))).lower (j:=min (2*i) (min (3*j) (2*j+2))+1) (by omega)
  have k8 := (((e93.mul (r.pow 2)).mul b)).lower (j:=min (2*i) (min (3*j) (2*j+2))+1) (by omega)
  have k9 := (((e135.high.mul r).mul (b.pow 5))).lower (j:=min (2*i) (min (3*j) (2*j+2))+1) (by omega)
  have k10 := (((e522.mul r).mul (b.pow 4))).lower (j:=min (2*i) (min (3*j) (2*j+2))+1) (by omega)
  have k11 := (((e615.mul r).mul (b.pow 3))).lower (j:=min (2*i) (min (3*j) (2*j+2))+1) (by omega)
  have k12 := (((e213.mul r).mul (b.pow 2))).lower (j:=min (2*i) (min (3*j) (2*j+2))+1) (by omega)
  have k13 := (((e9.high.mul r).mul b)).lower (j:=min (2*i) (min (3*j) (2*j+2))+1) (by omega)
  have k14 := ((e108.high.mul (b.pow 6))).lower (j:=min (2*i) (min (3*j) (2*j+2))+1) (by omega)
  have k15 := ((e378.high.mul (b.pow 5))).lower (j:=min (2*i) (min (3*j) (2*j+2))+1) (by omega)
  have k16 := ((e423.high.mul (b.pow 4))).lower (j:=min (2*i) (min (3*j) (2*j+2))+1) (by omega)
  exact ((((((((((((((((k0.add k1).add k2).add k3).add k4).add k5).add k6).add k7).add k8).add k9).add k10).add k11).add k12).add k13).add k14).add k15).add k16).neg.ofEq (by unfold F at f;linear_combination -f)

theorem spacing {S z : ℚ} (r : E S i) (b : H z 1)
    (g : 2 ≤ i) (f : F (S-1) (S-2) (z+1)=0) :
    ∃ j : ℤ, E z j ∧ 2≤j ∧ j < i ∧ (j=2 ∨ i=j+1) := by
  have a := (e2.mul (r.pow 2)).shift (show _ = 2*i by omega)
  have lo : ¬H z i := by
    intro u
    have w := shifted r.high u g (by omega) f
    have l := w.lower (j:=2*i+1) (by omega)
    have c := (e154.high.mul (u.pow 3)).lower (j:=2*i+1) (by omega)
    have d := (e9.high.mul (u.pow 2)).lower (j:=2*i+1) (by omega)
    have := a.full (((l.sub d).sub c).ofEq (by ring))
    omega
  have n : z≠0 := fun h => lo (Or.inl h)
  have vj := order n
  have ge := vj.full b
  have lt : v z < i := lt_of_not_ge (fun h => lo (Or.inr h))
  have u := shifted r.high vj.high g ge f
  have c := (e154.mul (vj.pow 3)).shift (show _ = 3*v z by omega)
  have d := (e9.mul (vj.pow 2)).shift (show _ = 2*v z+2 by omega)
  have ge' : 2≤v z := by
    by_contra! ne
    have t := (c.after a.high (by omega)).plus d.high (by omega)
    have := t.full u
    omega
  refine ⟨_,vj,ge',lt,?_⟩
  by_cases l : v z=2
  · exact Or.inl l
  have w := c.lower (j:=min (2*i) (2*v z+2)+1) (by omega)
  have x := u.lower (j:=min (2*i) (2*v z+2)+1) (by omega)
  have eq := balance a d ((x.sub w).ofEq (by ring))
  omega

#print axioms spacing

end ThreeCubesResearch.QuadraticContact
