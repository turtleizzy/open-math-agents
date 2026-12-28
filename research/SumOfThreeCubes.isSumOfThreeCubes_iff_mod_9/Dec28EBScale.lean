import Dec28EBPole

namespace ThreeCubesResearch.QuadraticContact

local notation "v" => padicValRat 3
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

variable {p w x y D R T : ℚ} {i j k : ℤ}

theorem balance (h : E x i) (g : E y j) (z : H (x+y) (min i j+1)) : i=j := by
  rcases lt_trichotomy i j with l|l|l
  · have f := (h.plus g.high l).full z
    omega
  · exact l
  have f := (g.after h.high l).full z
  omega

theorem top_two (r : H R (3*k)) (d : H D 0) (t : H T i) (e : F R D T=0)
    (kp : 0<k) (ip : 0 ≤ i) : H (D^3*T^3+2*D^2*R^2) (min (3*i) (6*k)+2) := by
  have k0 := ((((e21.high.mul (d.pow 2)).mul r).mul (t.pow 2))).lower (j:=min (3*i) (6*k)+2) (by omega)
  have k1 := (((e45.high.mul (d.pow 2)).mul (t.pow 4))).lower (j:=min (3*i) (6*k)+2) (by omega)
  have k2 := ((((e3.high.mul d).mul (r.pow 2)).mul t)).lower (j:=min (3*i) (6*k)+2) (by omega)
  have k3 := ((((e45.high.mul d).mul r).mul (t.pow 3))).lower (j:=min (3*i) (6*k)+2) (by omega)
  have k4 := (((e135.high.mul d).mul (t.pow 5))).lower (j:=min (3*i) (6*k)+2) (by omega)
  have k5 := (((e9.high.mul (r.pow 2)).mul (t.pow 2))).lower (j:=min (3*i) (6*k)+2) (by omega)
  have k6 := (((e27.high.mul r).mul (t.pow 4))).lower (j:=min (3*i) (6*k)+2) (by omega)
  have k7 := ((e108.high.mul (t.pow 6))).lower (j:=min (3*i) (6*k)+2) (by omega)
  exact (((((((k0.add k1).add k2).add k3).add k4).add k5).add k6).add k7).neg.ofEq (by unfold F at e;linear_combination -e)

theorem unit_p (a : E p k) (b : E T i) (kp : 0≤k) (ip : 0 ≤ i)
    (e : F (p^3) (p^3-1) T=0) : k=0 := by
  by_contra ne
  have c := a.pow 3
  have d : E (p^3-1) 0 := by
    rw [sub_eq_add_neg]
    exact e1.neg.after c.high (by omega)
  have kp' : 0<k := by omega
  have h := top_two (k:=k) c.high d.high b.high e kp' ip
  have u : E ((p^3-1)^3*T^3) (3*i) := ((d.pow 3).mul (b.pow 3)).shift (by omega)
  have w : E (2*(p^3-1)^2*(p^3)^2) (6*k) :=
    ((e2.mul (d.pow 2)).mul (c.pow 2)).shift (by omega)
  have eq := balance u w (h.lower (by omega))
  have f : E (T/p^2) 0 := (b.div (a.pow 2)).shift (by omega)
  have z := h.div ((d.pow 2).mul (c.pow 2))
  have z' : H (2-(T/p^2)^3+p^3*(T/p^2)^3) 2 := by
    refine (z.lower (by omega : (2:ℤ) ≤ _)).ofEq ?_
    field_simp [a.ne,d.ne]
    ring
  have g := (c.mul (f.pow 3)).lower (j:=2) (by omega)
  exact cube_barrier f.high ((g.sub z').ofEq (by ring))

#print axioms unit_p

end ThreeCubesResearch.QuadraticContact
