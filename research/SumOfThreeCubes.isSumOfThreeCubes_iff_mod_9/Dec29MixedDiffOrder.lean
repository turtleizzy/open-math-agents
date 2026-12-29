import Dec29MixedDiffJet

/-! The exact order at three of any list of mixed differences. -/
namespace ThreeCubesResearch.MixedDiff

open Polynomial XS.Tri

def Exact (a : ℕ) (x : ℤ) : Prop := ∃ u : ℤ, x = 3^a*u ∧ ¬3 ∣ u

variable {a b d e : ℕ} {x y : ℤ}

theorem Exact.dvd (h : Exact a x) : (3:ℤ)^a ∣ x := by
  obtain ⟨u,hu,_⟩ := h
  exact ⟨u,hu⟩

theorem Exact.not_dvd (h : Exact a x) : ¬ (3:ℤ)^(a+1) ∣ x := by
  obtain ⟨u,rfl,hu⟩ := h
  rw [pow_succ]
  exact mt (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^a ≠ 0)).mp hu

theorem exact_of (h : (3:ℤ)^a ∣ x) (h' : ¬ (3:ℤ)^(a+1) ∣ x) : Exact a x := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t,rfl,fun ⟨q,hq⟩ => h' ⟨q,by rw [pow_succ,hq,mul_assoc]⟩⟩

theorem exact_nat (h : a ≠ 0) : Exact (padicValNat 3 a) a := by
  apply exact_of
  · exact_mod_cast (padicValNat_dvd_iff_le (p:=3) h).mpr le_rfl
  have he : ¬ (3:ℕ)^(padicValNat 3 a+1) ∣ a := by
    rw [padicValNat_dvd_iff_le h]
    omega
  exact_mod_cast he

theorem Exact.mul (h : Exact a x) (g : Exact b y) : Exact (a+b) (x*y) := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl,hv⟩ := g
  exact ⟨u*v,by rw [pow_add];ring,unit_mul hu hv⟩

theorem Exact.adjust (h : Exact a x) (g : (3:ℤ)^(a+1) ∣ y-x) : Exact a y := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,hv⟩ := g
  rw [pow_succ] at hv
  exact ⟨u+3*v,by linear_combination hv,by omega⟩

def Jets (P : ℤ[X]) (d a : ℕ) := Exact a (jet P d) ∧
    ∀ i : ℕ, d ≤ i → (3:ℤ)^a ∣ jet P i

theorem Jets.jump {P : ℤ[X]} (h : Jets P (d+1) a) (hx : Exact e x) (he : 0 < e) :
    Jets (MixedDiff.jump P x) d (e+a) := by
  have g (i : ℕ) (hi : d ≤ i) :
      (3:ℤ)^((e+a)+1) ∣ jet (MixedDiff.jump P x) i-x*jet P (i+1) := by
    rw [add_comm e a]
    exact jump_jet he hx.dvd P i (fun k hk => h.2 k (by omega))
  refine ⟨(hx.mul h.1).adjust (g d le_rfl),?_⟩
  intro i hi
  have ha : (3:ℤ)^(e+a) ∣ x*jet P (i+1) := by
    rw [pow_add]
    exact mul_dvd_mul hx.dvd (h.2 _ (by omega))
  exact (dvd_sub_left ha).mp ((pow_dvd_pow _ (by omega)).trans (g i hi))

def weight (L : List ℕ) := (L.map (fun i => 1+padicValNat 3 i)).sum

def mixed : List ℕ → (ℕ → ℤ) → ℕ → ℤ
  | [], f => f
  | i :: L, f => mixed L (fun j => f (j+i)-f j)

theorem exact_mixed {P : ℤ[X]} (hx : Exact 1 x) (L : List ℕ)
    (hp : 0 ∉ L) (h : Jets P L.length a) :
    Exact (weight L+a) (mixed L (fun j => P.eval (x*j)) 0) := by
  induction L generalizing P a with
  | nil => simpa [mixed,weight,jet] using h.1
  | cons i L ih =>
    simp only [List.mem_cons,not_or] at hp
    rw [mixed]
    have he : (fun j : ℕ => P.eval (x*(j+i:ℕ))-P.eval (x*j)) =
        (fun j : ℕ => (jump P (x*i)).eval (x*j)) := by
      funext j
      simp [jump,mul_add]
    rw [he]
    have hh := ih hp.2 (h.jump (d:=L.length)
      (hx.mul (exact_nat (Ne.symm hp.1))) (by omega))
    simpa only [weight,List.map_cons,List.sum_cons,add_assoc,add_left_comm,add_comm] using hh

#print axioms exact_mixed

end ThreeCubesResearch.MixedDiff
