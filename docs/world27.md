# 第27ワールド：構造として数学を見る

第40回、Math215 第II巻第27章（本文268〜272ページ）、演習27.2(1)〜(4)。

演習27.2(1)は記述式：全単射だけでなく、指定した演算・関係を保ち、逆写像も構造を保つことが必要。第5問は具体例であって記述問題全体の代替ではない。

同じ濃度と同型は異なる。特定の写像の失敗から、すべての同型写像の不存在は導けない。加法のような二項演算については全単射の正方向の保存から逆方向の保存が従うが、一般の半順序ではそうとは限らない。

第18ワールドの exercise18_5、第17ワールドの posOne、第4ワールドの PosNat を再利用する。教科書の正の自然数に合わせる。

Cauchy列とDedekind切断の完備順序体としての同型の完全な形式化はこの章では行わない。

## 1. 1だけ移動する写像の左逆

1だけ移動する写像の左逆。定義と既習の定理を一つずつ使いましょう。

```lean

example (n : ℤ) : (n + 1) - 1 = n := by
  omega

```



## 2. 1だけ移動する写像の右逆

1だけ移動する写像の右逆。定義と既習の定理を一つずつ使いましょう。

```lean

example (n : ℤ) : (n - 1) + 1 = n := by
  omega

```



## 3. 全単射の情報を取り出す

Equiv は写像・逆写像・二つの逆写像の性質をまとめた型です。

```lean

example : Function.Bijective TextII.shiftEquiv := by
  constructor
  exact TextII.shiftEquiv.injective
  exact TextII.shiftEquiv.surjective

```



## 4. 逆写像との合成

逆写像との合成。定義と既習の定理を一つずつ使いましょう。

```lean

example (n : ℤ) : TextII.shiftEquiv.symm (TextII.shiftEquiv n) = n ∧ TextII.shiftEquiv (TextII.shiftEquiv.symm n) = n := by
  constructor
  exact TextII.shiftEquiv.symm_apply_apply n
  exact TextII.shiftEquiv.apply_symm_apply n

```



## 5. 演習27.2(1)の具体例：全単射でも加法を保たない

記述式の演習27.2(1)：全単射だけではなく指定された演算や関係の保存（逆方向も）を確認する必要があります。一つの写像の失敗は二対象の非同型を意味しません。

```lean

example : ¬ TextII.PreservesAdd TextII.shiftEquiv := by
  intro h
  have h0 := h 0 0
  change ((0 : ℤ) + 0) + 1 = (0 + 1) + (0 + 1) at h0
  norm_num at h0

```



## 6. 同じ全単射は順序を保つ

同じ全単射は順序を保つ。定義と既習の定理を一つずつ使いましょう。

```lean

example : Monotone TextII.shiftEquiv := by
  intro x y hxy
  change x + 1 ≤ y + 1
  omega

```



## 7. 順序の保存と反映

順序の保存と反映。定義と既習の定理を一つずつ使いましょう。

```lean

example (x y : ℤ) : TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y := by
  change x + 1 ≤ y + 1 ↔ x ≤ y
  omega

```



## 8. OrderIsoは順序の同値を持つ

Equiv は全単射のみ、OrderIso は順序の保存と反映まで含むデータです。

```lean

example (x y : ℤ) : TextII.shiftOrderIso x ≤ TextII.shiftOrderIso y ↔ x ≤ y := by
  change TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y
  exact TextII.shiftOrderIff x y

```



## 9. 等号だけの関係は半順序

等号だけの関係は半順序。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.RelRefl TextII.eqOrder ∧ TextII.RelAntisymm TextII.eqOrder ∧ TextII.RelTrans TextII.eqOrder := by
  refine ⟨?_, ?_, ?_⟩
  intro x
  rfl
  intro x y hxy hyx
  exact hxy
  intro x y z hxy hyz
  exact Eq.trans hxy hyz

```



## 10. 二元の鎖の反射性

二元の鎖の反射性。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.RelRefl TextII.chainOrder := by
  intro x
  left
  rfl

```



## 11. 二元の鎖の反対称性

二元の鎖の反対称性。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.RelAntisymm TextII.chainOrder := by
  intro x y hxy hyx
  rcases hxy with he | ⟨hx, hy⟩
  exact he
  rcases hyx with he | ⟨hyf, hxt⟩
  exact he.symm
  have hbad : false = true := hx.symm.trans hxt
  cases hbad

```



## 12. 二元の鎖の推移性

二元の鎖の推移性。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.RelTrans TextII.chainOrder := by
  intro x y z hxy hyz
  rcases hxy with he | ⟨hx, hy⟩
  subst x
  exact hyz
  rcases hyz with he | ⟨hyf, hz⟩
  subst z
  exact Or.inr ⟨hx, hy⟩
  have hbad : true = false := hy.symm.trans hyf
  cases hbad

```



## 13. 半順序の反例：正方向は順序を保つ

半順序の反例：正方向は順序を保つ。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.RelPreserving TextII.eqOrder TextII.chainOrder (fun x => x) := by
  intro x y hxy
  change x = y at hxy
  change x = y ∨ (x = false ∧ y = true)
  exact Or.inl hxy

```



## 14. 半順序の反例：逆方向は順序を保たない

恒等写像は全単射ですが、比較不能な元がある半順序では逆方向まで保存するとは限りません。

```lean

example : ¬ TextII.RelPreserving TextII.chainOrder TextII.eqOrder (fun x => x) := by
  intro h
  have hft : TextII.chainOrder false true := Or.inr ⟨rfl, rfl⟩
  have hbad := h false true hft
  change false = true at hbad
  cases hbad

```



## 15. 全順序を定義域とする単射は順序を反映する

全射性はまだ不要です。定義域の全順序性・終域の反対称性・単射性・順序保存が重要です。

```lean

example {α β : Type*} [LinearOrder α] [PartialOrder β] (f : α → β) (hf : Function.Injective f) (hm : Monotone f) (x y : α) (hxy : f x ≤ f y) : x ≤ y := by
  by_contra hn
  have hyx : y < x := lt_of_not_ge hn
  have hfyx : f y ≤ f x := hm (le_of_lt hyx)
  have he : f x = f y := le_antisymm hxy hfyx
  have heq : x = y := hf he
  exact hn (le_of_eq heq)

```



## 16. 全順序からの順序を保つ全単射の逆も順序を保つ

全順序からの順序を保つ全単射の逆も順序を保つ。定義と既習の定理を一つずつ使いましょう。

```lean

example {α β : Type*} [LinearOrder α] [PartialOrder β] (e : α ≃ β) (hm : Monotone e) : Monotone e.symm := by
  intro u v huv
  apply TextII.reflectsOrder e e.injective hm
  rw [e.apply_symm_apply u, e.apply_symm_apply v]
  exact huv

```



## 17. 部分型の元を構成する

部分型の元を構成する。定義と既習の定理を一つずつ使いましょう。

```lean

example : Nonempty TextII.EvenInt := by
  refine ⟨⟨6, ?_⟩⟩
  refine ⟨3, ?_⟩
  norm_num

```



## 18. 偶数の加法についての閉性

偶数の加法についての閉性。定義と既習の定理を一つずつ使いましょう。

```lean

example (x y : TextII.EvenInt) : ∃ n : ℤ, x.val + y.val = 2 * n := by
  rcases x.property with ⟨m, hm⟩
  rcases y.property with ⟨n, hn⟩
  refine ⟨m + n, ?_⟩
  rw [hm, hn]
  ring

```



## 19. 整数から偶数全体への単射性

整数から偶数全体への単射性。定義と既習の定理を一つずつ使いましょう。

```lean

example : Function.Injective TextII.evenDouble := by
  intro m n h
  have hv := congrArg (fun z : TextII.EvenInt => z.val) h
  change 2 * m = 2 * n at hv
  omega

```



## 20. 整数から偶数全体への全射性

整数から偶数全体への全射性。定義と既習の定理を一つずつ使いましょう。

```lean

example : Function.Surjective TextII.evenDouble := by
  intro z
  rcases z.property with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  apply Subtype.ext
  change 2 * n = z.val
  exact hn.symm

```



## 21. 例27.1：整数と偶数全体は同じ濃度

例27.1：整数と偶数全体は同じ濃度。定義と既習の定理を一つずつ使いましょう。

```lean

example : Function.Bijective TextII.evenDouble := by
  constructor
  exact TextII.evenDoubleInj
  exact TextII.evenDoubleSurj

```



## 22. 例27.1：2倍する写像は加法を保つ

偶数の加法は閉性を証明した後、instance : Add EvenInt で定義しました。Add だけでは結合性などは仮定されません。

```lean

example : TextII.PreservesAdd TextII.evenDouble := by
  intro m n
  apply Subtype.ext
  change 2 * (m + n) = 2 * m + 2 * n
  ring

```



## 23. 演習27.2(3)：加法を保つ全単射の逆も加法を保つ

二項演算の存在だけを仮定し、群や環の法則は使いません。

```lean

example {α β : Type*} [Add α] [Add β] (e : α ≃ β) (h : TextII.PreservesAdd e) : TextII.PreservesAdd e.symm := by
  intro u v
  apply e.injective
  rw [h (e.symm u) (e.symm v)]
  rw [e.apply_symm_apply (u + v), e.apply_symm_apply u, e.apply_symm_apply v]

```



## 24. 偶数から整数への逆写像も加法を保つ

偶数から整数への逆写像も加法を保つ。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.PreservesAdd TextII.evenEquiv.symm := by
  apply TextII.inversePreservesAdd
  change TextII.PreservesAdd TextII.evenDouble
  exact TextII.evenDoubleAdd

```



## 25. AddEquivから加法の保存を取り出す

AddEquiv は加法を保つ Equiv です。構造を含む型を用意すれば同じ性質を毎回証明し直す必要はありません。

```lean

example (m n : ℤ) : TextII.evenAddEquiv (m + n) = TextII.evenAddEquiv m + TextII.evenAddEquiv n := by
  exact TextII.evenAddEquiv.map_add m n

```



## 26. 演習27.2(2)：2倍する写像は乗法を保たない

演習27.2(2)：2倍する写像は乗法を保たない。定義と既習の定理を一つずつ使いましょう。

```lean

example : ¬ (∀ m n : ℤ, (TextII.evenDouble (m * n)).val = (TextII.evenDouble m).val * (TextII.evenDouble n).val) := by
  intro h
  have he := h 1 1
  change (2 : ℤ) * (1 * 1) = (2 * 1) * (2 * 1) at he
  norm_num at he

```



## 27. 1は偶数ではない

1は偶数ではない。定義と既習の定理を一つずつ使いましょう。

```lean

example : ¬ ∃ n : ℤ, (1 : ℤ) = 2 * n := by
  intro h
  rcases h with ⟨n, hn⟩
  omega

```



## 28. 乗法を保つ全射は1の像を左単位元に送る

乗法を保つ全射は1の像を左単位元に送る。定義と既習の定理を一つずつ使いましょう。

```lean

example (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) (y : TextII.EvenInt) : (f 1).val * y.val = y.val := by
  rcases hs y with ⟨n, hn⟩
  have he := hm 1 n
  rw [one_mul, hn] at he
  exact he.symm

```



## 29. 乗法を保つ全射は存在しない

全射性だけで矛盾します。特定の写像の失敗ではなく、すべての候補を排除します。

```lean

example (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) : False := by
  have he := TextII.mulUnitImage f hs hm (TextII.evenDouble 1)
  change (f 1).val * 2 = 2 at he
  have hone : (f 1).val = 1 := by omega
  have hev := (f 1).property
  rw [hone] at hev
  exact TextII.oneNotEven hev

```



## 30. 整数と偶数全体は乗法について同型でない

整数と偶数全体は乗法について同型でない。定義と既習の定理を一つずつ使いましょう。

```lean

example : ¬ ∃ f : ℤ → TextII.EvenInt, Function.Bijective f ∧ ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val := by
  intro h
  rcases h with ⟨f, hf, hm⟩
  exact TextII.noMulSurj f hf.2 hm

```



## 31. 正の自然数の最小元は1

正の自然数の最小元は1。定義と既習の定理を一つずつ使いましょう。

```lean

example (n : TextII.PosNat) : TextII.posOne ≤ n := by
  have hn := n.property
  change 1 ≤ n.val
  omega

```



## 32. 順序を保つ全射は最小元を最小元に送る

順序を保つ全射は最小元を最小元に送る。定義と既習の定理を一つずつ使いましょう。

```lean

example {α β : Type*} [Preorder α] [Preorder β] (f : α → β) (hm : Monotone f) (hs : Function.Surjective f) (a : α) (ha : ∀ x : α, a ≤ x) (y : β) : f a ≤ y := by
  rcases hs y with ⟨x, hx⟩
  have hax : a ≤ x := ha x
  have hfx : f a ≤ f x := hm hax
  rw [hx] at hfx
  exact hfx

```



## 33. 演習27.2(4)：正の自然数から整数への順序保存全射はない

演習27.2(4)：正の自然数から整数への順序保存全射はない。定義と既習の定理を一つずつ使いましょう。

```lean

example (f : TextII.PosNat → ℤ) (hm : Monotone f) (hs : Function.Surjective f) : False := by
  have h := TextII.monotoneImageLeast f hm hs TextII.posOne TextII.posOneLeast (f TextII.posOne - 1)
  omega

```



## 34. 自然数と整数は通常の順序について同型でない

自然数と整数は通常の順序について同型でない。定義と既習の定理を一つずつ使いましょう。

```lean

example : ¬ ∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f := by
  intro h
  rcases h with ⟨f, hf, hm⟩
  exact TextII.noMonotoneSurj f hm hf.2

```



## 35. 同じ濃度でも順序同型とは限らない

同じ濃度でも順序同型とは限らない。定義と既習の定理を一つずつ使いましょう。

```lean

example : TextII.SameSize TextII.PosNat ℤ ∧ ¬ (∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f) := by
  constructor
  exact TextII.exercise18_5
  exact TextII.noOrderBijection

```



## 36. 加法同型関係の反射性

加法同型関係の反射性。定義と既習の定理を一つずつ使いましょう。

```lean

example (α : Type*) [Add α] : TextII.AddIsoExists α α := by
  exact ⟨AddEquiv.refl α⟩

```



## 37. 加法同型関係の対称性

加法同型関係の対称性。定義と既習の定理を一つずつ使いましょう。

```lean

example {α β : Type*} [Add α] [Add β] (h : TextII.AddIsoExists α β) : TextII.AddIsoExists β α := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩

```



## 38. 加法同型関係の推移性

加法同型関係の推移性。定義と既習の定理を一つずつ使いましょう。

```lean

example {α β γ : Type*} [Add α] [Add β] [Add γ] (h₁ : TextII.AddIsoExists α β) (h₂ : TextII.AddIsoExists β γ) : TextII.AddIsoExists α γ := by
  rcases h₁ with ⟨e⟩
  rcases h₂ with ⟨f⟩
  exact ⟨e.trans f⟩

```



## 39. 総仕上げ：整数と偶数全体は加法同型

同じ台集合や濃度だけでなく、注目する構造を指定することが大切です。実数の二つの構成の完備順序体としての同型はここでは証明しません。

```lean

example : TextII.AddIsoExists ℤ TextII.EvenInt := by
  exact ⟨TextII.evenAddEquiv⟩

```


