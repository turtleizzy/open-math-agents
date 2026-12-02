import FirstPathCongruence
import ThreeAdicEndpointRows
import ThreeAdicTargetTransfer
import UniformLocalDirections

/-! Transfer of the fifteen certified tangent directions from the five
representative targets to each admissible target outside 9ℤ. -/
namespace ThreeCubesResearch.ThreeAdicEndpointTransfer
open CubicPath UniformFirstPath ThreeAdicEndpointRows UniformPrimeProgressions
open TangentPencil TangentLifts

/-- The complete local data, including the powers of three removed by the
two-endpoint construction. The local direction can accommodate either sign
of the unit in the first endpoint scalar. -/
structure Selected (n target : ℤ) where
  j : Fin 14
  v : ℤ
  P : Point ℤ
  S : ℤ
  e₀ : ℤ
  ν : ℕ
  w : ℕ
  k : ℕ
  g : ℕ
  row_lt : j.val<13
  parameter_ne : v≠0
  endpoint : actual n j v=scale (3^ν) P
  pair : pairSum j P=3^w*S
  initial : initialScale j=3^k*e₀
  pair_unit : ¬3∣S
  initial_unit : ¬3∣e₀
  denominator_unit : ¬3∣P 3
  numerator_unit : ∃ i : Fin 3, ¬3∣P i.castSucc
  content : g=1 ∨ g=3
  content_iff : g=3 ↔ ∀ i : Fin 3, ¬3∣P i.castSucc
  admits : ∀ c : ℤ, (c≡e₀^2 [ZMOD 9] ∨ c≡ -(e₀^2) [ZMOD 9]) →
    Admits n (scale S P) g (c*target) (g*9)

private theorem cancel_close {a b f m : ℤ} (h : a≡f*b [ZMOD f*m]) :
    ∃ q : ℤ, a=f*q ∧ q≡b [ZMOD m] := by
  obtain ⟨z,hz⟩ := h.symm.dvd
  refine ⟨b+m*z,by linear_combination hz,?_⟩
  exact Int.modEq_iff_dvd.2 ⟨-z,by ring⟩

private theorem not_three {x : ℤ} (h : ¬3∣x) :
    (x:ZMod 9)≠0 ∧ (x:ZMod 9)≠3 ∧ (x:ZMod 9)≠6 := by
  have aux (v : ℤ) (hv : 3∣v) : (x:ZMod 9)≠(v:ZMod 9) := by
    intro eq
    have := ((ZMod.intCast_eq_intCast_iff ..).1 eq).dvd
    omega
  exact ⟨by simpa using aux 0 (dvd_zero _),by simpa using aux 3 (dvd_refl _),
    by simpa using aux 6 (by decide)⟩

private theorem pick_row {n t : ℤ} (ad : n%9≠4 ∧ n%9≠5) (h9 : ¬9∣n) (ht : ¬3∣t) :
    ∃ (l : Fin 15) (h : ℤ), ¬3∣h ∧ (n*h^3≡rep l [ZMOD (3:ℤ)^1390]) ∧
      (t≡h*value l [ZMOD 9] ∨ t≡ -(h*value l) [ZMOD 9]) := by
  obtain ⟨r,hr,possible⟩ := ThreeAdicTargetTransfer.classify ad h9
  obtain ⟨h,hh,hd⟩ := possible 1388
  have hr' : ∃ i : Fin 5, (![1,2,3,6,12] : Fin 5 → ℤ) i=r := by
    rcases hr with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  obtain ⟨i,hi⟩ := hr'
  obtain ⟨h1,h3,h6⟩ := not_three hh
  obtain ⟨t1,t3,t6⟩ := not_three ht
  obtain ⟨l,he,hv⟩ := cover i h t h1 h3 h6 t1 t3 t6
  refine ⟨l,h,hh,Int.modEq_iff_dvd.2 (by rwa [he,hi]),?_⟩
  rcases hv with hv|hv
  · left; apply (ZMod.intCast_eq_intCast_iff ..).1; simpa only [Int.cast_mul] using hv
  · right; apply (ZMod.intCast_eq_intCast_iff ..).1; simpa only [Int.cast_neg,Int.cast_mul] using hv

private theorem sign_product {a b c d : ℤ}
    (ha : a≡b [ZMOD 9] ∨ a≡ -b [ZMOD 9]) (hc : c≡d [ZMOD 9] ∨ c≡ -d [ZMOD 9]) :
    a*c≡b*d [ZMOD 9] ∨ a*c≡ -(b*d) [ZMOD 9] := by
  rcases ha with h|h <;> rcases hc with k|k
  · exact Or.inl (h.mul k)
  · exact Or.inr (by simpa using h.mul k)
  · exact Or.inr (by simpa using h.mul k)
  · exact Or.inl (by simpa using h.mul k)

private theorem from_ints {n e : ℤ} {P U : Point ℤ} {g m : ℕ}
    (hU : U 3=0) (hm : (m:ℤ)∣dot P U)
    (hc : P 3*cubic U≡(g:ℤ)*e [ZMOD (m:ℤ)]) :
    Admits n P g e m := by
  refine ⟨reduce m U,?_,by simp [reduce,hU],?_⟩
  · rw [←reduce_mix]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2
    simpa [CubicPath.mix,dot,hU] using hm
  · rw [← congrFun (reduce_third m n P U) 3]
    have eq := (ZMod.intCast_eq_intCast_iff ..).2 hc
    simpa [reduce,third,surface,CubicPath.mix,cubic,hU,mul_comm] using eq

private theorem from_both {n e d : ℤ} {P U : Point ℤ} {g : ℕ}
    (hU : U 3=0) (hm : (g:ℤ)*9∣dot P U)
    (hc : P 3*cubic U≡(g:ℤ)*d [ZMOD (g:ℤ)*9])
    (hd : e≡d [ZMOD 9] ∨ e≡ -d [ZMOD 9]) :
    Admits n P g e (g*9) := by
  rcases hd with hd|hd
  · apply from_ints (U:=U) hU
    · simpa using hm
    · simpa using hc.trans (hd.symm.mul_left' (c:=(g:ℤ)))
  · let V : Point ℤ := fun i => -U i
    apply from_ints (U:=V) (by simp [V,hU])
    · have he : dot P V= -dot P U := by dsimp [dot,V]; ring
      simpa [he] using hm
    · have he : P 3*cubic V= -(P 3*cubic U) := by dsimp [cubic,V]; ring
      rw [he]
      have e' := (Int.neg_modEq_neg.2 hc).trans
        (show -( (g:ℤ)*d)≡(g:ℤ)*e [ZMOD (g:ℤ)*9] by simpa using hd.symm.mul_left' (c:=(g:ℤ)))
      simpa using e'


private theorem twist_scale (h s : ℤ) (P : Point ℤ) :
    twist h (scale s P)=scale s (twist h P) := by
  funext i; fin_cases i <;> simp [twist,scale] <;> ring

private theorem pair_close {j : Fin 14} {h m : ℤ} {P Q : Point ℤ}
    (hPQ : ∀ i, P i≡twist h Q i [ZMOD m]) :
    pairSum j P≡pairSum j Q [ZMOD m] := by
  by_cases hj : UniformFiberBezout.omitZero j
  · simpa [pairSum,hj,twist] using (hPQ 1).add (hPQ 2)
  · simpa [pairSum,hj,twist] using (hPQ 0).add (hPQ 2)

/-- For every target and unit residue in this range, one of the first
paths has the endpoint with the required normalized tangent congruence. -/
theorem select {n target : ℤ} (ad : n%9≠4 ∧ n%9≠5) (h9 : ¬9∣n) (ht : ¬3∣target) :
    Nonempty (Selected n target) := by
  obtain ⟨l,h,hh,hn,htarget⟩ := pick_row ad h9 ht
  obtain ⟨hraw,hpair,hinitial,hS,he₀,hpd,hnum,hg,hv,hbound,hgiff,hU,hlin,hcube⟩ := good l
  have pEq : raw l=scale (3^nu l) (point l) := funext hraw
  let T : ℕ := nu l+weight l+3
  let m : ℤ := 3^weight l*27
  have modEq : (3:ℤ)^T=3^nu l*m := by dsimp [T,m]; rw [pow_add,pow_add]; ring
  have hn' : n*h^3≡rep l [ZMOD ((3^T:ℕ):ℤ)] := by
    simpa using hn.of_dvd (pow_dvd_pow (3:ℤ) hbound)
  have C := FirstPathCongruence.actual_modEq hn' (base l) (row l)
  have C' (i : Fin 4) : actual n (row l) (h*base l) i≡
      3^nu l*twist h (point l) i [ZMOD 3^nu l*m] := by
    have e := C i
    change actual n (row l) (h*base l) i≡twist h (raw l) i [ZMOD ((3^T:ℕ):ℤ)] at e
    simpa only [pEq,twist_scale,scale,Nat.cast_pow,Nat.cast_ofNat,modEq] using e
  choose P eP pmod using fun i => cancel_close (C' i)
  have pairC := pair_close (j:=row l) pmod
  rw [hpair] at pairC
  obtain ⟨S,eS,Smod⟩ := cancel_close pairC
  have mod27 : (27:ℤ)∣m := dvd_mul_left _ _
  have p27 (i : Fin 4) := (pmod i).of_dvd mod27
  have p3 (i : Fin 3) : P i.castSucc≡point l i.castSucc [ZMOD 3] := by
    have e := (p27 i.castSucc).of_dvd (by decide : (3:ℤ)∣27)
    fin_cases i <;> exact e
  have d27 : P 3≡h*point l 3 [ZMOD 27] := p27 3
  have hd : ¬3∣P 3 := by
    intro bad
    have hh' := ((d27.of_dvd (by decide : (3:ℤ)∣27)).dvd_iff.1 bad)
    exact ((show Prime (3:ℤ) by norm_num).dvd_mul.1 hh').elim hh hpd
  have nunit : ∀ i : Fin 3, (¬3∣P i.castSucc) ↔ ¬3∣point l i.castSucc :=
    fun i => not_congr (p3 i).dvd_iff
  refine ⟨⟨row l,h*base l,P,S,eunit l,nu l,weight l,exponent l,factor l,
    (by exact (show ∀ a : Fin 15, (row a).val<13 by decide) l),
    mul_ne_zero (fun z => hh (z ▸ dvd_zero _)) hv,funext eP,eS,hinitial,
    fun bad => hS ((Smod.of_dvd (by decide : (3:ℤ)∣27)).dvd_iff.mp bad),
    he₀,hd,?_,hg,?_,?_⟩⟩
  · obtain ⟨i,hi⟩ := hnum; exact ⟨i,(nunit i).2 hi⟩
  · exact hgiff.trans (forall_congr' (fun i => (nunit i).symm))
  · intro c hc
    have dg : (factor l:ℤ)*9∣27 := by rcases hg with g|g <;> rw [g] <;> decide
    have Wcomp (i : Fin 3) :
        P i.castSucc≡point l i.castSucc [ZMOD (factor l:ℤ)*9] := by
      have e := (p27 i.castSucc).of_dvd dg
      fin_cases i <;> exact e
    have pm (U : Point ℤ) : dot P U≡dot (point l) U [ZMOD (factor l:ℤ)*9] :=
      (((Wcomp 0).pow 2).mul_right _).add (((Wcomp 1).pow 2).mul_right _) |>.add
        (((Wcomp 2).pow 2).mul_right _)
    have dS : S*P 3≡h*(sunit l*point l 3) [ZMOD (factor l:ℤ)*9] := by
      simpa only [mul_left_comm (sunit l) h] using ((Smod.of_dvd dg).mul (d27.of_dvd dg))
    have wi := (pm (direction l)).dvd_iff.2 (dg.trans hlin)
    have linear : (factor l:ℤ)*9∣dot (scale S P) (direction l) := by
      have e : dot (scale S P) (direction l)=S^2*dot P (direction l) := by dsimp [dot,scale]; ring
      rw [e]; exact dvd_mul_of_dvd_right wi _
    have cube : scale S P 3*cubic (direction l)≡
        (factor l:ℤ)*(eunit l^2*(h*value l)) [ZMOD (factor l:ℤ)*9] := by
      change S*P 3*cubic (direction l)≡_ [ZMOD _]
      refine (dS.mul_right _).trans ?_
      convert hcube.mul_left h using 1 <;> ring
    exact from_both hU linear cube (sign_product hc htarget)

#print axioms select
end ThreeCubesResearch.ThreeAdicEndpointTransfer
