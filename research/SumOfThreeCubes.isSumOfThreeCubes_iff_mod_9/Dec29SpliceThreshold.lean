import Dec29SpliceCombine
import Dec28XSTriUniform

/-! The local condition gives every fixed rate. A common row for all rates gives exactly integral solubility. -/
namespace ThreeCubesResearch.Splice

open Stride XS

def Valid (n : ℤ) (T : ℕ → Vec) : Prop :=
  Coherent T ∧ ∀ j, (modulus j:ℤ)^2 ∣ cube (T j)-n

def Thin (T : ℕ → Vec) (c : ℕ) : Prop :=
  ∃ J : ℕ, ∀ j ≥ J, ∀ i, |T j i| ≤ (modulus j:ℤ)*2^(j/c)

theorem absorb {T : ℕ → Vec} {c L D : ℕ} (P : Parts D L)
    (u : 0< c) (w : L=4*c+4) (H : Vec)
    (s : ∀ j i, |T j i| ≤ H i * ((modulus j:ℤ)*P.B j)) :
    Thin T c := by
  obtain ⟨k,a⟩ := height (|H 0|+|H 1|+|H 2|)
  have e := (le_abs_self _).trans a
  refine ⟨k*(2*c),?_⟩
  intro j l i
  have z : k≤ j/(2*c) := (Nat.le_div_iff_mul_le (by omega : 0<2*c)).mpr l
  have x : H i ≤ 2^k := by
    apply (le_abs_self _).trans
    apply le_trans _ e
    fin_cases i
    · exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))
    · exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))
    · exact le_add_of_nonneg_left (by positivity)
  have y : (P.B j:ℤ) ≤ 2^(j/(2*c)) := by
    exact_mod_cast (P.bound j).trans (pow_le_pow_right₀ (by decide) (cost_le _ _ _ u w))
  have b : k+j/(2*c) ≤ j/c := by
    rw [mul_comm 2 c,←Nat.div_div_eq_div_mul] at z ⊢
    omega
  calc
    |T j i| ≤ H i*((modulus j:ℤ)*P.B j) := s j i
    _ ≤ 2^k*((modulus j:ℤ)*P.B j) := mul_le_mul_of_nonneg_right x (by positivity)
    _ = (modulus j:ℤ)*(2^k*P.B j) := by ring
    _ ≤ (modulus j:ℤ)*(2^k*2^(j/(2*c))) := by gcongr
    _ ≤ (modulus j:ℤ)*2^(j/c) := by rw [←pow_add];gcongr;norm_num

theorem narrow {n : ℤ} (hn : Tri.Admissible n) (c : ℕ) (u : 0< c) :
    ∃ T, Valid n T ∧ Thin T c := by
  by_cases nz : n=0
  · subst n
    exact ⟨fun _ => 0,⟨fun j i => by simp,fun j => by simp [cube]⟩,constant_slim 0 c u⟩
  let L := 4*c+4
  obtain ⟨D,E,A,B,d,a,t,p⟩ := source nz hn L
  obtain ⟨P⟩ := parts a t
  obtain ⟨T,q,v,b⟩ := combine P p d
  exact ⟨T,⟨q,v⟩,absorb P u rfl (fun i => |E| *|A i| +(|D| +1)*|B i|) b⟩

theorem fixed (n : ℤ) :
    (¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) ↔ ∀ c : ℕ, 0< c → ∃ T, Valid n T ∧ Thin T c := by
  refine ⟨fun h => narrow h,?_⟩
  intro f
  obtain ⟨T,h,_⟩ := f 1 (by decide)
  have d : (3:ℤ)∣(modulus 8:ℤ) := by
    exact Int.natCast_dvd_natCast.mpr (show 3∣modulus 8 from every 2 8)
  have v : (9:ℤ)∣(modulus 8:ℤ)^2 := pow_dvd_pow_of_dvd d 2
  exact Tri.admissible_of_level (x:=T 8 0) (y:=T 8 1) (z:=T 8 2) (v.trans (h.2 8))

theorem simultaneous (n : ℤ) :
    (∃ x y z : ℤ, x^3+y^3+z^3=n) ↔ ∃ T, Valid n T ∧ ∀ c : ℕ, 0< c → Thin T c := by
  constructor
  · rintro ⟨x,y,z,e⟩
    exact ⟨fun _ => ![x,y,z],⟨fun j i => by simp,fun j => by simp [cube,e]⟩,constant_slim _⟩
  rintro ⟨T,h,t⟩
  exact recover h.1 t ⟨0,fun j _ => h.2 j⟩

#print axioms narrow
#print axioms fixed
#print axioms simultaneous

end ThreeCubesResearch.Splice
