import TotalSumGoodPlaces

/-! A single absolute arithmetic progression of total coordinate sums whose
planes have integral local points at every prime. -/
namespace ThreeCubesResearch.TotalSumLocalProgression
open TotalSumSpectralStrip TotalSumLocalSeeds

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem shapes : ∀ r : Fin 729,
    let (_,b,c) := wildSeed r.val
    (c=0 ∧ (b=1 ∨ b= -1)) ∨ ((c=1 ∨ c= -1) ∧ b=4*c) := by decide +kernel

theorem at_three (n : ℤ) (h4 : n%9≠4) (h5 : n%9≠5) :
    ∃ s₀ : ℤ, ∀ s : ℤ, 27∣s-s₀ → ∃ x y : ℤ_[3], cubic (s:ℤ_[3]) x y=n := by
  let r : Fin 729 := ⟨(n%729).toNat,by omega⟩
  have hr : (r.val:ℤ)=n%729 := by dsimp [r];omega
  have rem : n=729*(n/729)+(r.val:ℤ) := by omega
  have R4 : r.val%9≠4 := by omega
  have R5 : r.val%9≠5 := by omega
  obtain ⟨a,b,c,E⟩ : ∃ a b c : ℤ, wildSeed r.val=(a,b,c) := by
    rcases h : wildSeed r.val with ⟨a,b,c⟩
    exact ⟨a,b,c,rfl⟩
  have T := table r R4 R5
  rw [E] at T
  have dvd : 729∣a^3+b^3+c^3-(r.val:ℤ) := Int.dvd_of_emod_eq_zero T.1
  obtain ⟨v,hv⟩ := dvd
  have shape := shapes r
  rw [E] at shape
  refine ⟨a+b+c,?_⟩
  intro s hs
  obtain ⟨t,ht⟩ := hs
  let C := c+27*t
  let k := 9*(v-n/729)+c^2*t+27*c*t^2+243*t^3
  have value : a^3+b^3+C^3-n=81*k := by dsimp [C,k];linear_combination hv-rem
  have sum : s=a+b+C := by dsimp [C];linarith
  rw [sum]
  have Cmod : (C:ZMod 3)=c := by dsimp [C];push_cast;rw [show (27:ZMod 3)=0 by decide];ring
  rcases shape with ⟨cz,bz⟩|⟨cu,bc⟩
  · have slope : ((b^2-C^2:ℤ):ZMod 3)≠0 := by
      push_cast;rw [Cmod,cz];rcases bz with bp|bp <;> rw [bp] <;> norm_num
    obtain ⟨y,hy⟩ := mixed_lift a b C n (9*k) (by linear_combination value) slope
    exact ⟨a,y,hy⟩
  · have diff : b-C=3*(c-9*t) := by dsimp [C];linear_combination bc
    have slope : (((b+C)*(c-9*t):ℤ):ZMod 3)≠0 := by
      push_cast;rw [Cmod,bc,show (9:ZMod 3)=0 by decide]
      rcases cu with cp|cp <;> rw [cp] <;> norm_num <;> decide
    obtain ⟨y,hy⟩ := unit_lift a b C n k (c-9*t) value diff slope
    exact ⟨a,y,hy⟩

private theorem other {p : ℕ} [Fact p.Prime] (p3 : p≠3) (s n : ℤ)
    (two : (s:ZMod 2)=n) (five : (s:ZMod 5)=0) (seven : (s:ZMod 7)=1) :
    ∃ x y : ℤ_[p], cubic (s:ℤ_[p]) x y=n := by
  by_cases big : 11≤p
  · exact TotalSumGoodPlaces.padic big s n
  have prime : p.Prime := Fact.out
  have three : (3:ZMod p)≠0 := by
    intro eq
    have split := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ((ZMod.natCast_eq_zero_iff 3 p).mp eq)
    exact p3 (split.resolve_left prime.ne_one)
  have pp : p=2 ∨ p=5 ∨ p=7 := by
    interval_cases p <;> tauto
  rcases pp with eq|eq|eq
  · subst p
    apply TotalSumGoodPlaces.lift s n three
    rw [two];exact uniform_small.1 _
  · subst p
    apply TotalSumGoodPlaces.lift s n three
    rw [five];exact uniform_small.2.1 _
  · subst p
    apply TotalSumGoodPlaces.lift s n three
    rw [seven];exact uniform_small.2.2 _

theorem all_places (n : ℤ) (h4 : n%9≠4) (h5 : n%9≠5) :
    ∃ s₀ : ℤ, ∀ s : ℤ, 1890∣s-s₀ → ∀ (p : ℕ) [Fact p.Prime],
      ∃ x y z : ℤ_[p], x+y+z=s ∧ x^3+y^3+z^3=n := by
  obtain ⟨a,loc⟩ := at_three n h4 h5
  refine ⟨945*n+540+1540*a,?_⟩
  intro s hs p pp
  obtain ⟨t,ht⟩ := hs
  have locp : ∃ x y : ℤ_[p],cubic (s:ℤ_[p]) x y=n := by
    by_cases p3 : p=3
    · subst p;apply loc
      exact ⟨35*n+20+57*a+70*t,by linear_combination ht⟩
    apply other p3 s n
    · apply sub_eq_zero.mp
      rw [←Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨472*n+270+770*a+945*t,by linear_combination ht⟩
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨189*n+108+308*a+378*t,by linear_combination ht⟩
    · apply sub_eq_zero.mp
      rw [←Int.cast_one (R:=ZMod 7),←Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨135*n+77+220*a+270*t,by linear_combination ht⟩
  obtain ⟨x,y,e⟩ := locp
  exact ⟨x,y,s-x-y,by ring,e⟩

theorem nine_all_places (n : ℤ) (hn : 9∣n) :
    ∃ s₀ : ℤ, ∀ s : ℤ, 210∣s-s₀ → ∀ (p : ℕ) [Fact p.Prime],
      ∃ x y z : ℤ_[p], x+y+z=s ∧ x^3+y^3+z^3=n := by
  refine ⟨105*n+120,?_⟩
  intro s hs p pp
  obtain ⟨t,ht⟩ := hs
  have locp : ∃ x y : ℤ_[p],cubic (s:ℤ_[p]) x y=n := by
    by_cases p3 : p=3
    · subst p
      obtain ⟨y,e⟩ := nine_plane s n ⟨35*n+40+70*t,by linear_combination ht⟩ hn
      exact ⟨1,y,e⟩
    apply other p3 s n
    · apply sub_eq_zero.mp
      rw [←Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨52*n+60+105*t,by linear_combination ht⟩
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨21*n+24+42*t,by linear_combination ht⟩
    · apply sub_eq_zero.mp
      rw [←Int.cast_one (R:=ZMod 7),←Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨15*n+17+30*t,by linear_combination ht⟩
  obtain ⟨x,y,e⟩ := locp
  exact ⟨x,y,s-x-y,by ring,e⟩

end ThreeCubesResearch.TotalSumLocalProgression
#print axioms ThreeCubesResearch.TotalSumLocalProgression.at_three
#print axioms ThreeCubesResearch.TotalSumLocalProgression.all_places
#print axioms ThreeCubesResearch.TotalSumLocalProgression.nine_all_places
