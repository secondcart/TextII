# 第14ワールド「単射・全射・全単射」

第27回・Math215 第II巻 第14章（184〜187ページ、演習14.4）。

単射は出力の等号から入力の等号を導き、全射は出力に応じて入力を選びます。全単射と逆写像の存在・一意性を形式化します。定義域・終域の変更は別々に扱います。

## 1. 単射の定義を読む（★☆☆）

単射性は、出力の等号から入力の等号を導く性質です。Leanでは入力は暗黙引数ですが、intro で導入できます。

```lean
example {α β : Type*} (f : α → β) (h : ∀ a b, f a = f b → a = b) : Function.Injective f := by
  intro a b hab
  exact h a b hab
```

単射の証明では、入力の等号を結論にします。

## 2. 一次写像は単射（★☆☆）

affine は実数を 2x+1 に対応させる写像です。出力の等号から入力の等号を導きます。

```lean
example : Function.Injective TextII.affine := by
  intro a b hab
  change 2 * a + 1 = 2 * b + 1 at hab
  linarith
```

一次式の計算は linarith に任せ、単射性の論理構造を意識します。

## 3. 全射の定義を読む（★☆☆）

全射性は終域のすべての元に対して入力が存在する性質です。入力は出力 y に応じて選べます。

```lean
example {α β : Type*} (f : α → β) (h : ∀ y : β, ∃ x : α, f x = y) : Function.Surjective f := by
  intro y
  exact h y
```

全射性は全称量化の後に存在量化が続く命題です。

## 4. 一次写像は全射（★★☆）

出力 y を指定されたとき、どの入力から y に到達するかを考えます。

```lean
example : Function.Surjective TextII.affine := by
  intro y
  refine ⟨(y - 1) / 2, ?_⟩
  change 2 * ((y - 1) / 2) + 1 = y
  ring
```

証人を選ぶことが全射性の証明の中心です。

## 5. 全射と像が終域に一致すること（★★★）

第13ワールドの像 Set.range を用いて全射の定義を別の形で表現します。

```lean
example {α β : Type*} (f : α → β) : Function.Surjective f ↔ Set.range f = Set.univ := by
  constructor
  intro hf
  apply Set.ext
  intro y
  change (∃ x, f x = y) ↔ True
  constructor
  intro hy
  exact True.intro
  intro hy
  exact hf y
  intro h
  intro y
  have hy : y ∈ (Set.univ : Set β) := True.intro
  rw [← h] at hy
  exact hy
```

全射性は終域と像が一致することと同値です。

## 6. 平方写像の二つの値（★☆☆）

単射でないことを示す反例を準備します。1 と -1 は異なる入力です。

```lean
example : TextII.squareMap 1 = TextII.squareMap (-1) := by
  unfold TextII.squareMap
  norm_num
```

次の問題でこの等式を単射性の仮定に適用します。

## 7. 平方写像は単射でない（★★☆）

異なる入力 1 と -1 が同じ値を取ることを使います。hf の暗黙引数は出力の等号から推論されます。

```lean
example : ¬ Function.Injective TextII.squareMap := by
  intro hf
  have hbad : (1 : ℝ) = -1 := hf TextII.squareEqualValues
  norm_num at hbad
```

非単射性の証明には、異なる入力で出力が一致する反例が一つあれば十分です。

## 8. 平方写像は全射でない（★★☆）

終域は実数全体ですが、平方写像の像は非負の実数です。

```lean
example : ¬ Function.Surjective TextII.squareMap := by
  intro hf
  rcases hf (-1) with ⟨x, hx⟩
  change x ^ 2 = -1 at hx
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  linarith
```

非全射性の証明には、到達できない終域の元を一つ選びます。

## 9. 一次写像は全単射（★☆☆）

二つの性質を別々に証明してから、一つの全単射性の証明にまとめます。

```lean
example : Function.Bijective TextII.affine := by
  constructor
  exact TextII.affineInjective
  exact TextII.affineSurjective
```

全単射性は単射性と全射性の両方を必要とします。

## 10. 全単射と入力の一意存在（★★★）

全単射では出力ごとに入力がただ一つ存在します。第4ワールドの一意存在量化を再利用します。

```lean
example {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∀ y : β, ∃! x : α, f x = y := by
  constructor
  intro hf y
  rcases hf with ⟨hi, hs⟩
  rcases hs y with ⟨x, hx⟩
  refine ⟨x, hx, ?_⟩
  intro z hz
  have heq : f z = f x := hz.trans hx.symm
  exact hi heq
  intro h
  constructor
  intro a b hab
  rcases h (f a) with ⟨x, hx, huniq⟩
  have ha : a = x := huniq a rfl
  have hb : b = x := huniq b hab.symm
  exact ha.trans hb.symm
  intro y
  rcases h y with ⟨x, hx, huniq⟩
  exact ⟨x, hx⟩
```

存在は全射性、一意性は単射性に対応しています。

## 11. 一次写像の逆：左から合成（★★☆）

一次写像の逆の候補は y ↦ (y-1)/2 です。まず g ∘ f = id を確認します。

```lean
example : TextII.affineInv ∘ TextII.affine = id := by
  funext x
  change (2 * x + 1 - 1) / 2 = x
  ring
```

左側の合成が恒等写像であることを確認できました。

## 12. 一次写像の逆：右から合成（★★☆）

もう一方の合成 f ∘ g = id も確認します。

```lean
example : TextII.affine ∘ TextII.affineInv = id := by
  funext y
  change 2 * ((y - 1) / 2) + 1 = y
  ring
```

両方の等式が成立したので affineInv は逆写像です。

## 13. 存在証明から証人を選ぶ（★☆☆）

Classical.choose h は存在証明 h から対象を選びます。選んだ対象の性質は Classical.choose_spec h で得ます。選択は一般に計算アルゴリズムを与えません。

```lean
example {α : Type*} (P : α → Prop) (h : ∃ x, P x) : P (Classical.choose h) := by
  exact Classical.choose_spec h
```

次は全射性を使って逆向きの写像を定義します。

## 14. 全射から構成した写像は右逆写像（★★☆）

inverseOfSurj f hs y は全射性 hs が保証する入力から一つを選ぶ noncomputable def です。ここでは単射性は仮定しません。

```lean
example {α β : Type*} (f : α → β) (hs : Function.Surjective f) (y : β) : f (TextII.inverseOfSurj f hs y) = y := by
  unfold TextII.inverseOfSurj
  exact Classical.choose_spec (hs y)
```

全射性だけで右逆写像を構成できました。

## 15. 単射性を使って左逆写像を得る（★★☆）

全射性で選んだ入力が元の入力と一致することを、単射性を使って示します。

```lean
example {α β : Type*} (f : α → β) (hi : Function.Injective f) (hs : Function.Surjective f) (x : α) : TextII.inverseOfSurj f hs (f x) = x := by
  apply hi
  exact TextII.inverseRight f hs (f x)
```

全単射なら同じ逆向きの写像が左逆写像にもなります。

## 16. 左逆写像があれば単射（★★☆）

左逆写像の条件は任意の x について g (f x) = x です。講座の calc を一手ずつの書き換えに直しています。

```lean
example {α β : Type*} {f : α → β} {g : β → α} (hl : Function.LeftInverse g f) : Function.Injective f := by
  intro a b hab
  have heq : g (f a) = g (f b) := congrArg g hab
  rw [hl a, hl b] at heq
  exact heq
```

左逆写像が存在すれば単射性が従います。

## 17. 右逆写像があれば全射（★★☆）

右逆写像の条件は任意の y について f (g y) = y です。

```lean
example {α β : Type*} {f : α → β} {g : β → α} (hr : Function.RightInverse g f) : Function.Surjective f := by
  intro y
  refine ⟨g y, ?_⟩
  exact hr y
```

右逆写像が存在すれば全射性が従います。

## 18. 合成の等号から左逆写像の条件へ（★★☆）

第13ワールドの congrArg を利用して、合成写像の等号を値の等号に変えます。

```lean
example {α β : Type*} {f : α → β} {g : β → α} (hl : g ∘ f = id) : Function.LeftInverse g f := by
  intro x
  exact congrArg (fun k : α → α => k x) hl
```

左逆写像の述語と合成の等号を結び付けました。

## 19. 合成の等号から右逆写像の条件へ（★★☆）

今度は終域上の合成写像を考えます。

```lean
example {α β : Type*} {f : α → β} {g : β → α} (hr : f ∘ g = id) : Function.RightInverse g f := by
  intro y
  exact congrArg (fun k : β → β => k y) hr
```

両側の合成の等号から、点ごとの逆写像の条件を取り出せるようになりました。

## 20. 定理14.3：全単射と逆写像の存在（★★★）

補助定理を組み合わせて、教科書の定理14.3の両方向を証明します。

```lean
example {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∃ g : β → α, g ∘ f = id ∧ f ∘ g = id := by
  constructor
  intro hf
  rcases hf with ⟨hi, hs⟩
  refine ⟨TextII.inverseOfSurj f hs, ?_, ?_⟩
  funext x
  exact TextII.inverseLeft f hi hs x
  funext y
  exact TextII.inverseRight f hs y
  intro h
  rcases h with ⟨g, hl, hr⟩
  have hleft : Function.LeftInverse g f := TextII.leftFromComp hl
  have hright : Function.RightInverse g f := TextII.rightFromComp hr
  constructor
  exact TextII.injectiveOfLeft hleft
  exact TextII.surjectiveOfRight hright
```

全単射であることと、両側の逆写像が存在することが同値になりました。

## 21. 定理14.3：逆写像の一意性（★★★）

左逆写像 g と右逆写像 h があれば、その二つは等しくなります。講座の合成による calc 証明と同じ推論を、点ごとの等式で行います。

```lean
example {α β : Type*} (f : α → β) (g h : β → α) (hg : g ∘ f = id) (hh : f ∘ h = id) : g = h := by
  funext y
  have hl : Function.LeftInverse g f := TextII.leftFromComp hg
  have hr : Function.RightInverse h f := TextII.rightFromComp hh
  have heq : g (f (h y)) = h y := hl (h y)
  rw [hr y] at heq
  exact heq
```

逆写像は存在すれば一意です。

## 22. 片側逆写像の反例：左の合成（★★☆）

Unit は一元型、Bool は二元型です。oneToTwo は false を返し、twoToOne は () を返します。

```lean
example : TextII.twoToOne ∘ TextII.oneToTwo = id := by
  funext x
  cases x
  rfl
```

左側の合成は恒等写像になります。

## 23. 片側逆写像の反例：右の合成は異なる（★★☆）

左側の合成は成立しましたが、右側の合成も成立するとは限りません。

```lean
example : TextII.oneToTwo ∘ TextII.twoToOne ≠ id := by
  intro h
  have hbad : false = true := congrArg (fun k : Bool → Bool => k true) h
  cases hbad
```

片側だけでは全単射性を保証できません。写像の役割を交換すれば逆方向の反例にもなります。

## 24. 演習14.4(1)-A：整数の二倍は単射（★★☆）

doubleInt は整数から整数への写像 n ↦ 2n です。

```lean
example : Function.Injective TextII.doubleInt := by
  intro a b hab
  change 2 * a = 2 * b at hab
  omega
```

整数上でも二倍写像は単射です。

## 25. 演習14.4(1)-B：整数の二倍は全射でない（★★☆）

同じ二倍の式でも、実数上と整数上では全射性が異なります。

```lean
example : ¬ Function.Surjective TextII.doubleInt := by
  intro hf
  rcases hf 1 with ⟨n, hn⟩
  change 2 * n = 1 at hn
  omega
```

整数の二倍写像は単射ですが全射ではありません。

## 26. 非負実数を終域とする平方写像の値（★★☆）

第13ワールドの squareToNonneg は終域だけを非負実数に変更した写像です。

```lean
example : TextII.squareToNonneg 1 = TextII.squareToNonneg (-1) := by
  apply Subtype.ext
  exact TextII.squareEqualValues
```

終域を変更しても、1 と -1 の出力の一致は変わりません。

## 27. 演習14.4(2)-A：終域を変えても非単射（★★☆）

終域を非負実数に変更した平方写像について、単射性の否定を証明します。

```lean
example : ¬ Function.Injective TextII.squareToNonneg := by
  intro hf
  have hbad : (1 : ℝ) = -1 := hf TextII.nonnegCodomainEqual
  norm_num at hbad
```

終域の変更はこの写像を単射にはしません。

## 28. 演習14.4(2)-B：終域を変えると全射（★★★）

終域の元 y は値 y.val と非負性 y.property を備えています。

```lean
example : Function.Surjective TextII.squareToNonneg := by
  intro y
  refine ⟨Real.sqrt y.val, ?_⟩
  apply Subtype.ext
  change (Real.sqrt y.val) ^ 2 = y.val
  exact Real.sq_sqrt y.property
```

この写像は全射ですが非単射です。

## 29. 補充：非負実数上の平方は単射（★★★）

定義域と終域の両方を非負実数にした squareOnNonneg を考えます。

```lean
example : Function.Injective TextII.squareOnNonneg := by
  intro a b hab
  have hs : a.val ^ 2 = b.val ^ 2 := congrArg Subtype.val hab
  have hr := congrArg Real.sqrt hs
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hr
  apply Subtype.ext
  exact hr
```

入力を非負に制限したことが単射性の証明に必要です。

## 30. 補充：非負実数上の平方は全射（★★★）

今度は入力も部分型です。平方根が非負である証明も必要です。

```lean
example : Function.Surjective TextII.squareOnNonneg := by
  intro y
  refine ⟨⟨Real.sqrt y.val, Real.sqrt_nonneg _⟩, ?_⟩
  apply Subtype.ext
  change (Real.sqrt y.val) ^ 2 = y.val
  exact Real.sq_sqrt y.property
```

定義域の制限後も、終域のすべての元に到達できます。

## 31. 補充：非負実数上の平方は全単射（★☆☆）

二つの性質を組み合わせて、非負実数上の平方写像が全単射であることを示します。

```lean
example : Function.Bijective TextII.squareOnNonneg := by
  constructor
  exact TextII.squareOnNonnegInjective
  exact TextII.squareOnNonnegSurjective
```

平方根はこの全単射の逆写像です。

## 32. 総仕上げ：平方写像の逆写像の存在（★★☆）

非負実数上の平方写像について、定理14.3を再利用します。

```lean
example : ∃ g : TextII.NonnegReal → TextII.NonnegReal, g ∘ TextII.squareOnNonneg = id ∧ TextII.squareOnNonneg ∘ g = id := by
  apply (TextII.bijectiveIffInverse TextII.squareOnNonneg).mp
  exact TextII.squareOnNonnegBijective
```

全単射と逆写像の存在を結び付けられました。次は像と逆像に進みます。

## 補助教材

`Test/World14Supplement.lean` に calc による別証明、Equiv の構成、平方根による具体的な逆写像の両側の等式を収録しました。ゲームでは一行ずつ実行するため calc を用いません。
