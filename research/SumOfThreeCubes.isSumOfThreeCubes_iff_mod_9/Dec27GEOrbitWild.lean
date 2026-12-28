import Dec27GEOrbitSquare

/-! The two exceptional odd primes for the square class selector. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit

def Admissible (N : ℤ) : Prop := N%9=0 ∨ N%9=2 ∨ N%9=6 ∨ N%9=8

private theorem compatible {m a x y : ℤ} (h : x ≡ y [ZMOD m]) :
    V x a ≡ V y a [ZMOD m] := by
  exact ((h.mul_left 4).sub_right 1).sub
    (((((h.sub_right 1).add_right a).sub_right (a^3)).pow 3).mul_left 4)

private theorem scaled (q : ℕ) [Fact q.Prime] {d e : ℤ}
    (he : d=(q:ℤ)^2*e) (sq : IsSquare (e:ℤ_[q])) : IsSquare (d:ℤ_[q]) := by
  obtain ⟨w,h⟩ := (isSquare_iff_exists_sq _).mp sq
  rw [isSquare_iff_exists_sq]
  exact ⟨q*w,by rw [he];push_cast;rw [h,mul_pow]⟩

private theorem three_one {d : ℤ} (h : d%3=1) : IsSquare (d:ℤ_[3]) := by
  have e : (d:ZMod 3)=1 := by
    simpa using (ZMod.intCast_eq_intCast_iff d 1 3).mpr (by unfold Int.ModEq;omega)
  exact root (q:=3) (by decide) 1 one_ne_zero (by rw [e];ring)

private theorem three_check : ∀ N : Fin 81, Admissible N.val →
    ∃ a : Fin 27, (3:ℤ)∣(a.val:ℤ) ∧ ¬(3:ℤ)∣(a.val:ℤ)^3+1 ∧
      (V N.val a.val%9=3 ∨ V N.val a.val%81=27) := by
  unfold Admissible V
  decide +kernel

theorem at_three (N : ℤ) (hN : Admissible N) : ∃ a : ℤ, Choice 3 N a := by
  let i : Fin 81 := ⟨(N%81).toNat,by omega⟩
  have e : (i.val:ℤ)=N%81 := by dsimp [i];omega
  have h : Admissible i.val := by unfold Admissible at *;omega
  obtain ⟨a,m3,ha,hv⟩ := three_check i h
  refine ⟨a.val,ha,fun _ => m3,?_⟩
  intro d hd
  have f := compatible (a:=(a.val:ℤ))
    (show N ≡ i.val [ZMOD 81] by unfold Int.ModEq;omega)
  unfold Int.ModEq at hd f
  norm_num at hd
  rcases hv with v|v
  · exact three_one (by omega)
  · obtain ⟨k,hk⟩ := (show 9∣d by omega)
    exact scaled 3 (e:=k) (by norm_num;exact hk) (three_one (by omega))

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem seven_unit {d : ℤ} (h : d%7=1 ∨ d%7=4 ∨ d%7=2) :
    IsSquare (d:ℤ_[7]) := by
  have e : ∀ a : ZMod 7, a=1 ∨ a=4 ∨ a=2 → ∃ w : ZMod 7, w≠0 ∧ w^2=a := by decide
  have r : (d:ZMod 7)=1 ∨ (d:ZMod 7)=4 ∨ (d:ZMod 7)=2 := by
    have m := ZMod.intCast_mod d 7
    change ((d%7:ℤ):ZMod 7)=d at m
    rw [←m]
    rcases h with t|t|t <;> simp [t]
  obtain ⟨w,g,l⟩ := e _ r
  exact root (by decide) w g l

private def sevenA (N : ℕ) : ℤ := ((648484737923483330433329171311817426966013065105002173264651661732245757601550480607599208637487035349847210388830499740477792529220965863879662360176521507731155995565021656269542508128038377534605674708502092356443668341668797628906602509128186303997444228690016904939754228072247941442009684213907958792987655641627465768636431749505784577887633722420218503877610229118192803003793626336005616389029226483215270901510792381253177726817242986531812564350699620721181947857201710321814378556660557343300739689751404908428668609045121630633843036797782862592856180272217501728415397373380958868815148640270852851348525624777477769054539546720053749605439498066889544542607371078190919755879052234605166522958063246928664244908567316060302357797746579119446231443633104583232316788008993660885237224231294148946628626612224 >>> (8*N))%256:ℕ)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
private theorem seven_check : ∀ N : Fin 343,
    let a := sevenA N.val
    let v := V N.val a
    ¬(7:ℤ)∣a^3+1 ∧ (v%7=3 ∨ v%7=5 ∨ v%7=6 ∨
      v%343=147 ∨ v%343=245 ∨ v%343=294) := by
  unfold V sevenA
  decide +kernel

theorem at_seven (N : ℤ) : ∃ a : ℤ, Choice 7 N a := by
  let i : Fin 343 := ⟨(N%343).toNat,by omega⟩
  have e : (i.val:ℤ)=N%343 := by dsimp [i];omega
  have h := seven_check i
  let a := sevenA i.val
  refine ⟨a,h.1,by omega,?_⟩
  intro d hd
  have f := compatible (a:=a) (show N ≡ i.val [ZMOD 343] by unfold Int.ModEq;omega)
  unfold Int.ModEq at hd f
  norm_num at hd
  have v : V i.val a%7=3 ∨ V i.val a%7=5 ∨ V i.val a%7=6 ∨
      V i.val a%343=147 ∨ V i.val a%343=245 ∨ V i.val a%343=294 := h.2
  by_cases hk : 49∣d
  · obtain ⟨k,z⟩ := hk
    exact scaled 7 (e:=k) (by norm_num;exact z) (seven_unit (by omega))
  exact seven_unit (by omega)

theorem select_prime (N : ℤ) (h : Admissible N) (q : ℕ) [Fact q.Prime] :
    ∃ a : ℤ, Choice q N a := by
  by_cases l : q=2
  · subst q
    exact ⟨0,at_two N⟩
  by_cases k : q=3
  · subst q
    exact at_three N h
  by_cases t : q=7
  · subst q
    exact at_seven N
  have p : q.Prime := Fact.out
  have := p.two_le
  have ne : q≠4 := by intro a;rw [a] at p;exact (by decide : ¬Nat.Prime 4) p
  exact away (by omega) t N

#print axioms select_prime
end ThreeCubesResearch.GURec.State.Shift.Orbit
