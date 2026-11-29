import Stmt
open OMA.S_oeis_a306589
namespace A306
private def foldBits (xs : List ℕ) : ℕ := xs.foldr (· ||| ·) 0
private theorem bitFold (xs : List ℕ) (i : ℕ) : (foldBits xs).testBit i = true ↔ ∃ x ∈ xs, Nat.testBit x i = true := by
  induction xs with
  | nil => simp [foldBits]
  | cons a l ih => change (a ||| foldBits l).testBit i = true ↔ _; simp [Nat.testBit_or, ih]
private def posTerms := (List.range 17).flatMap fun e => [2^e,3^e] |>.filter (· ≤ 65536)
private theorem goodTerm (t : ℕ) (h : t ∈ posTerms) : IsTerm t ∧ IsTerm (-(t : ℤ)) := by
  simp [posTerms] at h
  obtain ⟨e, he, h⟩ := h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> constructor <;> refine ⟨e, ?_⟩ <;> push_cast <;> tauto
private def up : ℕ → ℕ
| 0 => 1 <<< 65536
| k+1 => let u := up k; foldBits (u :: posTerms.map (fun t => (u <<< t) ||| (u >>> t)))
private theorem up_ok (k i : ℕ) (h : (up k).testBit i = true) : ∃ j ≤ k, Reach j ((i:ℤ)-65536) := by
  induction k generalizing i with
  | zero =>
    change (Nat.testBit (1 <<< 65536) i) = true at h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at h
    obtain ⟨ha,hb⟩ := h
    have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb
    have := of_decide_eq_true ha
    exact ⟨0,by omega,by change (i:ℤ)-65536=0; omega⟩
  | succ k ih =>
    obtain ⟨s,hs,hb⟩ := (bitFold _ i).mp h
    rcases List.mem_cons.mp hs with rfl | hs
    · obtain ⟨j,hj,hr⟩ := ih i hb; exact ⟨j,by omega,hr⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight] at hb
    simp only [Bool.or_eq_true, Bool.and_eq_true,decide_eq_true_eq] at hb
    rcases hb with ⟨hle,hb⟩ | hb
    · obtain ⟨j,hj,hr⟩ := ih _ hb
      exact ⟨j+1,by omega, t,(goodTerm _ ht).1,by convert hr using 1 <;> omega⟩
    · obtain ⟨j,hj,hr⟩ := ih _ hb
      exact ⟨j+1,by omega,-(t:ℤ),(goodTerm _ ht).2,by convert hr using 1 <;> omega⟩
private def mask (n : ℕ) := (1 <<< n)-1
private theorem interval {k n : ℕ} (hc : ((up k >>> 65536) &&& mask n) = mask n) {i : ℕ} (hi : i < n) : ∃ j ≤ k, Reach j i := by
  have hm : (mask n).testBit i = true := by simp [mask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hi]
  have hh := congrArg (fun u : ℕ => u.testBit i) hc
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,hm,Bool.and_true] at hh
  simpa using up_ok k _ hh
set_option maxRecDepth 12000 in
private theorem upper4 {i : ℕ} (hi : i < 2581) : ∃ j ≤ 4, Reach j i := interval (k := 4) (n := 2581) (by rfl) hi
set_option maxRecDepth 12000 in
private theorem upper5 {i : ℕ} (hi : i < 27438) : ∃ j ≤ 5, Reach j i := interval (k := 5) (n := 27438) (by rfl) hi
private def M : ℤ := 10087262640
private def orb (b : ℤ) := (List.range 42).map (fun i => b^i % M)
private theorem inOrb (b : ℤ) (h : (orb b).all (fun x => decide ((x*b%M) ∈ orb b)) = true) (e : ℕ) : b^e % M ∈ orb b := by
  induction e with
  | zero => exact List.mem_map.mpr ⟨0, by decide, rfl⟩
  | succ e ih =>
    have hh := of_decide_eq_true (List.all_eq_true.mp h _ ih)
    rw [pow_succ]; convert hh using 1; exact ((show b^e ≡ b^e % M [ZMOD M] by simp [Int.ModEq]).mul_right b).eq 
private def rs : List ℤ := (0 :: ((orb 2 ++ orb 3).flatMap fun x => [x, -x%M])).eraseDups
private theorem inRs {t : ℤ} (h : IsTerm t) : t % M ∈ rs := by
  have h2 := inOrb 2 (by decide_cbv)
  have h3 := inOrb 3 (by decide_cbv)
  obtain ⟨e,he⟩ := h
  have go {b : ℤ} (hb : b%M ∈ orb 2 ++ orb 3) : b%M ∈ rs ∧ -b%M ∈ rs := by
    simp only [rs,List.mem_eraseDups,List.mem_cons,List.mem_flatMap]; constructor
    · exact Or.inr ⟨_,hb,by simp⟩
    · exact Or.inr ⟨_,hb,by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact Or.inr ((show b ≡ b%M [ZMOD M] by simp [Int.ModEq]).neg.eq)⟩
  rcases he with rfl|rfl|rfl|rfl
  · exact (go (List.mem_append_left _ (h2 e))).1
  · exact (go (List.mem_append_left _ (h2 e))).2
  · exact (go (List.mem_append_right _ (h3 e))).1
  · exact (go (List.mem_append_right _ (h3 e))).2
private def ix (m : ℕ) (z : ℤ) := (z % (m:ℤ)).toNat
private def shifts (m : ℕ) := (rs.map (ix m)).eraseDups
private def rot (m u r : ℕ) := ((u <<< r) &&& ((1 <<< m)-1)) ||| (u >>> (m-r))
private def bits (m : ℕ) : ℕ → ℕ
| 0 => 1
| k+1 => let u := bits m k; ((shifts m).map (rot m u)).foldr (· ||| ·) 0
private theorem foldIncl (l : List ℕ) {u : ℕ} (h : u ∈ l) (i : ℕ) (hi : u.testBit i = true) : (l.foldr (· ||| ·) 0).testBit i = true := by
  induction l with
  | nil => simp at h
  | cons a l ih => rcases List.mem_cons.mp h with rfl|h <;> simp [Nat.testBit_or, *]
private theorem roll {m u : ℕ} (hm : 0 < m) {x t : ℤ} (h : u.testBit (ix m x) = true) : (rot m u (ix m t)).testBit (ix m (x+t)) = true := by
  have hp : 0 < (m:ℤ) := by exact_mod_cast hm
  have bounds (a : ℤ) := And.intro (Int.emod_nonneg a hp.ne') (Int.emod_lt_of_pos a hp)
  have hx := bounds x; have ht := bounds t; have hy := bounds (x+t)
  have he := Int.add_emod x t (m:ℤ)
  have hy' : ix m (x+t) < m := by unfold ix; omega
  simp only [rot,Nat.testBit_or,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true hy',Bool.and_true,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  by_cases hc : x%(m:ℤ)+t%m < m
  · rw [Int.emod_eq_of_lt (by omega) hc] at he
    left; refine ⟨by unfold ix; omega, ?_⟩; convert h using 2 <;> unfold ix <;> omega
  · have he' : (x+t)%(m:ℤ) = x%m+t%m-m := by
      rw [he, ← Int.sub_emod_right]; apply Int.emod_eq_of_lt <;> omega
    right; convert h using 2 <;> unfold ix <;> omega
private theorem bitsOk {m : ℕ} (hm : 0 < m) (hd : (m:ℤ) ∣ M) (k : ℕ) {j : ℕ} (hj : j ≤ k) {z : ℤ} (hz : Reach j z) : (bits m k).testBit (ix m z) = true := by
  induction k generalizing j z with
  | zero =>
    have hj0 : j=0 := by omega
    subst j; change z=0 at hz; subst z; simp [ix,bits]
  | succ k ih =>
    have go {x t : ℤ} (ht : t%M ∈ rs) (hx : (bits m k).testBit (ix m x) = true) : (bits m (k+1)).testBit (ix m (x+t)) = true := by
      apply foldIncl _ _ _ (roll hm hx)
      apply List.mem_map.mpr; refine ⟨ix m t,?_,rfl⟩
      apply List.mem_eraseDups.mpr; exact List.mem_map.mpr ⟨_,ht,by simp [ix, Int.emod_emod_of_dvd _ hd]⟩
    cases j with
    | zero => simpa using go (x:=z) (t:=0) (by simp [rs]) (ih (by omega : 0 ≤ k) hz)
    | succ j => obtain ⟨t,ht,hr⟩ := hz; simpa using go (inRs ht) (ih (by omega : j ≤ k) hr)
private def g0 : ℕ × List ℤ := (65520, [2, 3, 27, 243, 512, 2187, 6561, 59049, 2097152, 14348907, 43048827, 129140163, 129146481, 373070853, 1119271689, 1162261467, 1162318329, 1497328048, 1891361744, 3357637677, 3486784401, 6600478239, 6729624963, 7939778992, 8589934592, 8925001173, 9550391728, 9699842151, 9714191787, 9958116159, 9958122477, 10044213813, 10070485424, 10072913031, 10072913733, 10085165488, 10086738352, 10087131568, 10087256079, 10087258544, 10087260453, 10087261911, 10087262128, 10087262397, 10087262512, 10087262608, 10087262613, 10087262636, 10087262637])
private def g1 : ℕ × List ℤ := (1594320, [0, 1, 4, 9, 16, 32, 64, 128, 256, 729, 2048, 4096, 8192, 16384, 19683, 32768, 65536, 131072, 177147, 1594323, 4194304, 4782969, 8388608, 13817439, 14349609, 16777216, 67108864, 124356951, 134217728, 373090563, 387420489, 387439443, 1073741824, 1119212559, 1120806963, 2147483648, 2521815664, 2994656096, 3357815067, 3362420889, 3486954987, 3782723488, 4097950448, 4294967296, 5043631312, 5043631328, 5989312192, 6304539152, 6724841751, 7092606544, 7565446976, 8195900896, 8924944311, 8967990951, 9013520816, 9699823197, 9713660319, 9714172077, 9818827184, 9953044912, 9962905689, 10020153776, 10044215919, 10045810323, 10053708208, 10078874032, 10082479671, 10083068336, 10086214064, 10086731199, 10087000496, 10087203591, 10087229872, 10087242957, 10087254448, 10087260592, 10087261616, 10087262384, 10087262559, 10087262576, 10087262624, 10087262631, 10087262639])
private def g2 : ℕ × List ℤ := (1398096, [81, 1024, 262144, 531441, 33554432, 43046721, 268435456, 8966455677, 8968050081, 10085668317, 10087262638])
private def g3 : ℕ × List ℤ := (478296, [373602321, 536870912, 10073445201, 10087262632])
private def g4 : ℕ × List ℤ := (597870, [1048576, 10087197104, 10087246256])
private def g5 : ℕ × List ℤ := (1535352, [5792295344, 10087085493])
private def g6 : ℕ × List ℤ := (3079140, [8, 524288])
private def g7 : ℕ × List ℤ := (956592, [41452317])
private def g8 : ℕ × List ℤ := (1454544, [6600307653])
private def g9 : ℕ × List ℤ := (3029208, [6729447573])
private def gs := [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9]
private def valid (g : ℕ × List ℤ) : Prop := 0 < g.1 ∧ (g.1 : ℤ) ∣ M ∧ ∀ r ∈ g.2, (bits g.1 4).testBit (ix g.1 (27438-r)) = false
set_option maxRecDepth 30000 in
private theorem v0 : valid g0 := by
  refine ⟨by decide, ⟨153957, rfl⟩, ?_⟩
  intro r hr
  have h : g0.2.all (fun r => !(bits g0.1 4).testBit (ix g0.1 (27438-r))) = true := by rfl
  simpa using List.all_eq_true.mp h r hr
set_option maxRecDepth 30000 in
private theorem v1 : valid g1 := by
  refine ⟨by decide, ⟨6327, rfl⟩, ?_⟩
  intro r hr
  have h : g1.2.all (fun r => !(bits g1.1 4).testBit (ix g1.1 (27438-r))) = true := by rfl
  simpa using List.all_eq_true.mp h r hr
set_option maxRecDepth 30000 in
private theorem v2 : valid g2 := by
  refine ⟨by decide, ⟨7215, rfl⟩, ?_⟩
  intro r hr
  have h : g2.2.all (fun r => !(bits g2.1 4).testBit (ix g2.1 (27438-r))) = true := by rfl
  simpa using List.all_eq_true.mp h r hr
set_option maxRecDepth 30000 in
private theorem v3 : valid g3 := by
  refine ⟨by decide, ⟨21090, rfl⟩, ?_⟩
  intro r hr
  have h : g3.2.all (fun r => !(bits g3.1 4).testBit (ix g3.1 (27438-r))) = true := by rfl
  simpa using List.all_eq_true.mp h r hr
set_option maxRecDepth 30000 in
private theorem v4 : valid g4 := by
  refine ⟨by decide, ⟨16872, rfl⟩, ?_⟩
  intro r hr
  have h : g4.2.all (fun r => !(bits g4.1 4).testBit (ix g4.1 (27438-r))) = true := by rfl
  simpa using List.all_eq_true.mp h r hr
set_option maxRecDepth 30000 in
private theorem v5 : valid g5 := by
  refine ⟨by decide, ⟨6570, rfl⟩, ?_⟩
  intro r hr
  have h : g5.2.all (fun r => !(bits g5.1 4).testBit (ix g5.1 (27438-r))) = true := by rfl
  simpa using List.all_eq_true.mp h r hr
set_option maxRecDepth 30000 in
private theorem v6 : valid g6 := by
  refine ⟨by decide, ⟨3276, rfl⟩, ?_⟩
  intro r hr
  have h : g6.2.all (fun r => !(bits g6.1 4).testBit (ix g6.1 (27438-r))) = true := by rfl
  simpa using List.all_eq_true.mp h r hr
set_option maxRecDepth 30000 in
private theorem v7 : valid g7 := by
  refine ⟨by decide, ⟨10545, rfl⟩, ?_⟩
  intro r hr
  have h : g7.2.all (fun r => !(bits g7.1 4).testBit (ix g7.1 (27438-r))) = true := by rfl
  simpa using List.all_eq_true.mp h r hr
set_option maxRecDepth 30000 in
private theorem v8 : valid g8 := by
  refine ⟨by decide, ⟨6935, rfl⟩, ?_⟩
  intro r hr
  have h : g8.2.all (fun r => !(bits g8.1 4).testBit (ix g8.1 (27438-r))) = true := by rfl
  simpa using List.all_eq_true.mp h r hr
set_option maxRecDepth 30000 in
private theorem v9 : valid g9 := by
  refine ⟨by decide, ⟨3330, rfl⟩, ?_⟩
  intro r hr
  have h : g9.2.all (fun r => !(bits g9.1 4).testBit (ix g9.1 (27438-r))) = true := by rfl
  simpa using List.all_eq_true.mp h r hr
private theorem vg : ∀ g ∈ gs, valid g := by
  intro g h; simp only [gs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact v0 | exact v1 | exact v2 | exact v3 | exact v4 | exact v5 | exact v6 | exact v7 | exact v8 | exact v9

set_option maxRecDepth 30000 in
private theorem lower5 (j : ℕ) (hj : j < 6) (h : Reach j 27438) : False := by
  cases j with
  | zero => exact (by decide : ¬((27438:ℤ)=0)) h
  | succ j =>
    obtain ⟨t,ht,hr⟩ := h
    have hc : rs.all (fun r => gs.any (fun g => decide (r ∈ g.2))) = true := by rfl
    obtain ⟨g,hg,htg⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ (inRs ht))
    obtain ⟨hm,hd,hbad⟩ := vg _ hg
    have hh := bitsOk hm hd 4 (by omega : j ≤ 4) hr
    have hne := hbad _ (of_decide_eq_true htg)
    have he : (27438:ℤ)-t ≡ 27438-(t%M) [ZMOD (g.1:ℤ)] := (Int.ModEq.refl _).sub ((show t ≡ t%M [ZMOD M] by simp [Int.ModEq]).of_dvd hd)
    unfold ix at hh hne; rw [he.eq] at hh; simp_all
set_option maxRecDepth 30000 in
private theorem lower4 (j : ℕ) (hj : j < 5) (h : Reach j 2581) : False := by
  have hh := bitsOk (m:=531440) (by decide) (by exact ⟨18981,rfl⟩) 4 (by omega : j ≤ 4) h
  have hne : (bits 531440 4).testBit (ix 531440 2581) = false := by rfl
  simp_all

private theorem least {n v : ℕ} (hv : 0 < v) (lo : ∀ j < n, ¬ Reach j v) (hvR : ∃ j ≤ n, Reach j v) (small : ∀ i : ℕ, i < v → ∃ j < n, Reach j i) : a n = v := by
  obtain ⟨j,hj,hr⟩ := hvR
  have hjn : j = n := by by_contra h; exact lo j (by omega) hr
  subst j
  have hmem : v ∈ {m : ℕ | 0 < m ∧ Reach n (m : ℤ) ∧ ∀ j < n, ¬ Reach j (m : ℤ)} := ⟨hv,hr,lo⟩
  apply Nat.le_antisymm (Nat.sInf_le hmem)
  by_contra hh
  change ¬ v ≤ a n at hh
  obtain ⟨q,hq,hrq⟩ := small (a n) (by omega)
  exact (Nat.sInf_mem ⟨_, hmem⟩).2.2 q hq hrq
set_option maxRecDepth 30000 in
 theorem answer : a 5 = 2581 ∧ a 6 = 27438 := by
  constructor
  · apply least (by decide) lower4 (interval (k:=5) (n:=2582) (by rfl) (by decide))
    intro i hi; obtain ⟨j,hj,h⟩ := upper4 hi; exact ⟨j,by omega,h⟩
  · apply least (by decide) lower5 (interval (k:=6) (n:=27439) (by rfl) (by decide))
    intro i hi; obtain ⟨j,hj,h⟩ := upper5 hi; exact ⟨j,by omega,h⟩
end A306
#print axioms A306.answer
