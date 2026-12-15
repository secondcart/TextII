# 第29ワールド：発展演習

第42回、Math215 第II巻第29章（本文280〜285ページ）。演習29.1〜29.4。初読時は後回しにしても構いません。

## 証明の道筋

29.1: 直積なら二元の成分を交換した点も含む。この性質を対角二点の集合は満たさない。片方が一元集合・空集合なら全射となる。

29.2: 誘導写像の存在条件は同値なら同じ値。単射条件は同じ値なら同値。全射性は商写像の全射性により元の写像と同値。商型から像への全単射を再構成する。

29.3: 教科書の第一の方法は重複のない正の番号 e(a) に対し 1 + Σ 2^(e(a)-1) を割り当てる。最大の異なる桁はそれ未満の桁の総和より大きい。第二の方法は最後の1までの有限0–1列に所属情報を記録する。空集合は空列。有限集合の場合も含む。ゲームでは講座の第三の証明（List → Finset の全射、有限な Set から Finset への単射）を形式化する。

29.4: 有理数との比較を記録する Ψ、交互配置 I、既習の三進級数 Φ の合成で平面から直線への単射を得る。逆方向は x ↦ (x,0)。第18ワールドの Schröder–Bernstein を適用する。濃度の一致は同相や次元の一致を意味しない。

有理数の稠密性は使用を認められている既存定理を利用する。列挙は全射であればよく重複を排除する必要はない。三進級数の収束・単射性は第20ワールドの証明を利用する。

## 1. 直積の成分を組み替える

直積の元は成分を独立に選び直しても所属します。

```lean

example {α β : Type*} (S : Set α) (T : Set β) (a a' : α) (b b' : β) (h : (a,b) ∈ S ×ˢ T) (h' : (a',b') ∈ S ×ˢ T) : (a,b') ∈ S ×ˢ T := by
  exact ⟨h.1, h'.2⟩

```



## 2. 対角二点の所属

false は0、true は1に対応します。

```lean

example : (false,false) ∈ TextII.diagonalTwo ∧ (true,true) ∈ TextII.diagonalTwo := by
  simp [TextII.diagonalTwo]

```



## 3. 対角集合に交差する点はない

直積なら存在するはずの交差点を調べます。

```lean

example : (false,true) ∉ TextII.diagonalTwo := by
  simp [TextII.diagonalTwo]

```



## 4. 演習29.1：直積を作る写像は一般には全射でない

全射でないことを示すには、一つ到達できない集合を見つければ十分です。

```lean

example : ¬ Function.Surjective (TextII.productMap (α := Bool) (β := Bool)) := by
  intro hf
  rcases hf TextII.diagonalTwo with ⟨⟨S,T⟩, h⟩
  change S ×ˢ T = TextII.diagonalTwo at h
  rcases TextII.diagonalTwoMembers with ⟨h00,h11⟩
  rw [← h] at h00 h11
  have h01 := TextII.productCross S T false true false true h00 h11
  rw [h] at h01
  exact TextII.diagonalTwoMissing h01

```



## 5. 片方が一元集合なら全射になる

一般には全射でないという主張は、すべての場合で全射でないという主張ではありません。空の型の場合も全射です。

```lean

example (β : Type*) : Function.Surjective (TextII.productMap (α := Unit) (β := β)) := by
  intro C
  refine ⟨(Set.univ, {b : β | ((), b) ∈ C}), ?_⟩
  apply Set.ext
  intro p
  rcases p with ⟨a,b⟩
  cases a
  change (() ∈ (Set.univ : Set Unit) ∧ ((),b) ∈ C) ↔ ((),b) ∈ C
  simp

```



## 6. 商型の代表元に対する計算規則

第16ワールドで定義した descend と projection を再利用します。

```lean

example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  rfl

```



## 7. 商型上の単射性から同値関係を得る

写像が同じ値を取る元を同値類で区別できないことを示します。

```lean

example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Injective (TextII.descend s f h)) : ∀ a b : α, f a = f b → s.r a b := by
  intro a b hab
  have he : TextII.descend s f h (TextII.projection s a) = TextII.descend s f h (TextII.projection s b) := hab
  have hq := hf he
  exact Quotient.exact hq

```



## 8. 同じ値なら同値という条件から単射性

講座の Quotient.inductionOn による証明と同じく代表元を取ります。ゲームでは既習の商写像の全射性を利用します。

```lean

example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : ∀ a b : α, f a = f b → s.r a b) : Function.Injective (TextII.descend s f h) := by
  intro x y hxy
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rcases TextII.projectionSurjective s y with ⟨b,hb⟩
  rw [← ha, ← hb] at hxy
  rw [← ha, ← hb]
  change f a = f b at hxy
  exact Quotient.sound (hf a b hxy)

```



## 9. 演習29.2(1)：商型上の単射性の必要十分条件

well-definedness と単射性の条件を区別しましょう。

```lean

example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Injective (TextII.descend s f h) ↔ (∀ a b : α, f a = f b → s.r a b) := by
  constructor
  exact TextII.descendInjForward s f h
  exact TextII.descendInjBackward s f h

```



## 10. 商型上の全射性から元の全射性

商写像そのものは常に全射です。

```lean

example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective (TextII.descend s f h)) : Function.Surjective f := by
  intro y
  rcases hf y with ⟨x,hx⟩
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rw [← ha] at hx
  exact ⟨a,hx⟩

```



## 11. 演習29.2(2)：商型上の全射性の必要十分条件

商型に移っても写像が到達する値は変わりません。

```lean

example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Surjective (TextII.descend s f h) ↔ Function.Surjective f := by
  constructor
  exact TextII.descendSurjForward s f h
  exact TextII.descendSurjective s f h

```



## 12. 商型を経由しても像は変わらない

全射性の同値より強い、像そのものの一致を確認します。

```lean

example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Set.range (TextII.descend s f h) = Set.range f := by
  ext y
  constructor
  intro hy
  rcases hy with ⟨x,hx⟩
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rw [← ha] at hx
  exact ⟨a,hx⟩
  intro hy
  rcases hy with ⟨a,ha⟩
  exact ⟨TextII.projection s a,ha⟩

```



## 13. 像の元の等号からファイバーの同値関係

同じ値に写る元を同一視する関係です。

```lean

example {α β : Type*} (f : α → β) (a b : α) (h : TextII.toRange f a = TextII.toRange f b) : (TextII.fiberSetoid f).r a b := by
  exact congrArg (fun y : Set.range f => y.val) h

```



## 14. 単射条件を使って商型から像への単射を再構成

第16ワールドの定理を今回の一般的な単射条件で再構成します。

```lean

example {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  apply (TextII.descendInjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  intro a b h
  exact TextII.reviewRangeFiber f a b h

```



## 15. 全射条件を使って商型から像への全射を再構成

像の元には定義によって原像が存在します。

```lean

example {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  apply (TextII.descendSurjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  exact TextII.toRangeSurjective f

```



## 16. 補充演習42.1：商型から像への全単射

今後の商群や商環における同型定理の考え方につながります。

```lean

example {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  constructor
  exact TextII.reviewQuotientRangeInj f
  exact TextII.reviewQuotientRangeSurj f

```



## 17. 商型と像の全単射は代表元の値を保つ

ここでの同型は集合としての全単射を指します。

```lean

example {α β : Type*} (f : α → β) (a : α) : (TextII.quotientRangeEquiv f (TextII.projection (TextII.fiberSetoid f) a)).val = f a := by
  rfl

```



## 18. 有限列から有限集合への写像は全射

教科書の二進符号化・有限0–1列への単射とは別に、講座では有限列からの全射を利用します。

```lean

example (α : Type*) : Function.Surjective (TextII.listToFiniteSet (α := α)) := by
  classical
  intro S
  refine ⟨S.toList, ?_⟩
  change S.toList.toFinset = S
  exact Finset.toList_toFinset S

```



## 19. 可算型の有限列全体は可算

各長さに分ける可算和の議論を思い出しましょう。

```lean

example (α : Type*) [Countable α] : Countable (List α) := by
  infer_instance

```



## 20. 可算型の有限集合全体は可算

有限列と有限集合では重複や順番の扱いが違います。

```lean

example (α : Type*) [Countable α] : Countable (Finset α) := by
  letI : Countable (List α) := TextII.reviewListCountable α
  exact (TextII.listToFiniteSetSurj α).countable

```



## 21. 有限集合への変換で元の集合を復元する

変換で所属情報が失われないことを確認します。

```lean

example {α : Type*} (S : TextII.FiniteSubsets α) : (TextII.finiteSubsetToFinset S : Set α) = S.val := by
  change (S.property.toFinset : Set α) = S.val
  exact Set.Finite.coe_toFinset S.property

```



## 22. 有限部分集合から有限集合への変換は単射

変換の単射性は元の情報が復元できることから従います。

```lean

example (α : Type*) : Function.Injective (TextII.finiteSubsetToFinset (α := α)) := by
  intro S T h
  apply Subtype.ext
  have he : (TextII.finiteSubsetToFinset S : Set α) = (TextII.finiteSubsetToFinset T : Set α) := congrArg (fun U : Finset α => (U : Set α)) h
  rw [TextII.finiteSubsetRoundtrip S, TextII.finiteSubsetRoundtrip T] at he
  exact he

```



## 23. 演習29.3：有限部分集合全体は可算

有限集合の場合も可算無限集合の場合も含む証明です。

```lean

example (α : Type*) [Countable α] : Countable (TextII.FiniteSubsets α) := by
  letI : Countable (Finset α) := TextII.reviewFinsetCountable α
  exact (TextII.finiteSubsetToFinsetInj α).countable

```



## 24. 実数直線から実数平面への単射

まず簡単な方向の単射を構成します。

```lean

example : Function.Injective TextII.lineToPlane := by
  intro x y h
  exact congrArg (fun p : ℝ × ℝ => p.1) h

```



## 25. 有理数の列挙の存在

列挙には重複があっても構いません。必要なのはすべての有理数が現れることです。

```lean

example : ∃ e : ℕ → ℚ, Function.Surjective e := by
  exact (TextII.countableIffEnumeration ℚ).mp TextII.rationalsCountable

```



## 26. 選んだ有理数の列挙は全射

この選び方は一般に計算可能な列挙アルゴリズムを与えません。

```lean

example : Function.Surjective TextII.ratEnum := by
  exact Classical.choose_spec TextII.reviewRatEnumeration

```



## 27. 異なる実数の間に現れる列挙の添字

有理数の稠密性は教科書が使用を認めている定理です。

```lean

example {x y : ℝ} (hxy : x < y) : ∃ n : ℕ, x < (TextII.ratEnum n : ℝ) ∧ (TextII.ratEnum n : ℝ) < y := by
  rcases exists_rat_btwn hxy with ⟨q,hx,hy⟩
  rcases TextII.ratEnumSurj q with ⟨n,hn⟩
  refine ⟨n, ?_⟩
  rw [hn]
  exact ⟨hx,hy⟩

```



## 28. 比較条件が偽ならビットは0

ここでは false が数学の0に対応します。

```lean

example (x : ℝ) (n : ℕ) (h : ¬ (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = false := by
  simp [TextII.psi, h]

```



## 29. 比較条件が真ならビットは1

ここでは true が数学の1に対応します。

```lean

example (x : ℝ) (n : ℕ) (h : (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = true := by
  simp [TextII.psi, h]

```



## 30. 異なる実数は比較列で区別できる

稠密性によって、異なる実数を必ず区別できる有理数が見つかります。

```lean

example {x y : ℝ} (hxy : x < y) : TextII.psi x ≠ TextII.psi y := by
  intro h
  rcases TextII.ratIndexBetween hxy with ⟨n,hx,hy⟩
  have hb : TextII.psi x n = TextII.psi y n := congrArg (fun s : TextII.BitSeq => s n) h
  have h0 := TextII.psiBitFalse x n (not_lt_of_ge (le_of_lt hx))
  have h1 := TextII.psiBitTrue y n hy
  exact Bool.noConfusion (h0.symm.trans (hb.trans h1))

```



## 31. 実数から無限0–1列への単射

全順序の三分律を利用して単射性を示します。

```lean

example : Function.Injective TextII.psi := by
  intro x y h
  rcases lt_trichotomy x y with hlt | heq | hgt
  exact False.elim (TextII.psiNeOfLt hlt h)
  exact heq
  exact False.elim (TextII.psiNeOfLt hgt h.symm)

```



## 32. 偶数添字から第一の列を復元する

Leanの添字は0から始まるので第一の列は偶数添字です。

```lean

example (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n) = p.1 n := by
  have hm : (2 * n) % 2 = 0 := by omega
  have hd : (2 * n) / 2 = n := by omega
  simp [TextII.interleave, hm, hd]

```



## 33. 奇数添字から第二の列を復元する

第二の列は奇数添字から復元します。

```lean

example (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n + 1) = p.2 n := by
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  simp [TextII.interleave, hm, hd]

```



## 34. 無限列の交互配置は単射

順序対の外延性と関数の外延性を組み合わせます。

```lean

example : Function.Injective TextII.interleave := by
  intro p q h
  apply Prod.ext
  funext n
  have he : TextII.interleave p (2 * n) = TextII.interleave q (2 * n) := congrArg (fun s : TextII.BitSeq => s (2 * n)) h
  rw [TextII.interleaveEven p n, TextII.interleaveEven q n] at he
  exact he
  funext n
  have he : TextII.interleave p (2 * n + 1) = TextII.interleave q (2 * n + 1) := congrArg (fun s : TextII.BitSeq => s (2 * n + 1)) h
  rw [TextII.interleaveOdd p n, TextII.interleaveOdd q n] at he
  exact he

```



## 35. 二つの実数を比較列の組へ送る単射

各成分の単射性から直積上の写像の単射性を得ます。

```lean

example : Function.Injective TextII.psiPair := by
  intro p q h
  apply Prod.ext
  apply TextII.psiInj
  exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.1) h
  apply TextII.psiInj
  exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.2) h

```



## 36. 実数平面から実数直線への単射

三進級数の収束性と単射性は第20ワールドで既に証明しました。新たに仮定する必要はありません。

```lean

example : Function.Injective TextII.planeToLine := by
  intro p q h
  apply TextII.psiPairInj
  apply TextII.interleaveInj
  apply TextII.ternaryInj
  exact h

```



## 37. 演習29.4：実数平面と実数直線の濃度は等しい

実数平面と直線の濃度が同じという主張であり、位相や次元が等しいとは主張していません。

```lean

example : Nonempty ((ℝ × ℝ) ≃ ℝ) := by
  rcases TextII.schroederBernstein TextII.planeToLine TextII.lineToPlane TextII.planeToLineInj TextII.lineToPlaneInj with ⟨g,hg⟩
  exact ⟨Equiv.ofBijective g hg⟩

```


