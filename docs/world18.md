# 第18回　濃度と全単射

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全53問。両向きの単射から全単射を作る Schröder–Bernstein の定理を証明することが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World18Supplement.lean)

## 第1問　濃度の一致の定義

集合そのものの等号と濃度の一致は異なります。`SameSize` は全単射の存在を表す命題です。

```lean
example {α β : Type*} : TextII.SameSize α β ↔ Nonempty (α ≃ β) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの型の濃度が等しいとは、その間に全単射が少なくとも一つあることです。どの対応を選ぶかまで決める必要はありません。

### Lean での証明

```lean
example {α β : Type*} : TextII.SameSize α β ↔ Nonempty (α ≃ β) := by
  rfl
```

</details>

## 第2問　全単射の存在と全単射性

`Equiv` は写像と逆写像を持つ構造です。`Nonempty` はそのような構造が存在することを主張します。

```lean
example {α β : Type*} : TextII.SameSize α β ↔ ∃ f : α → β, Function.Bijective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
逆写像を備えた対応からは全単射の写像が取り出せます。逆に写像が全単射なら、各出力の唯一の原像を使って逆写像を付けられます。

### Lean での証明

```lean
example {α β : Type*} : TextII.SameSize α β ↔ ∃ f : α → β, Function.Bijective f := by
  constructor
  intro h
  rcases h with ⟨e⟩
  exact ⟨e, e.bijective⟩
  intro h
  rcases h with ⟨f, hf⟩
  exact ⟨Equiv.ofBijective f hf⟩
```

</details>

## 第3問　反射性

`SameSize α β` は二つの型に全単射が存在することです。全単射のデータと、それが存在するという命題を区別します。

恒等写像は全単射です。`Equiv.refl` は恒等写像を全単射としてまとめたものです。

```lean
example (α : Type*) : TextII.SameSize α α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
どの元にもそれ自身を対応させる恒等写像を考える。その逆写像も恒等写像であるから、これは全単射である。よってどの集合も自分自身と同じ濃度を持つ。

### Lean での証明

```lean
example (α : Type*) : TextII.SameSize α α := by
  exact ⟨Equiv.refl α⟩
```

</details>

## 第4問　対称性

`SameSize α β` は二つの型に全単射が存在することです。全単射のデータと、それが存在するという命題を区別します。

全単射の逆写像も全単射です。

```lean
example {α β : Type*} (h : TextII.SameSize α β) : TextII.SameSize β α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
二つの集合が同じ濃度なら、第一の集合から第二の集合への全単射が存在する。その逆写像は第二の集合から第一の集合への全単射なので、両者の順を入れ替えても等濃である。

### Lean での証明

```lean
example {α β : Type*} (h : TextII.SameSize α β) : TextII.SameSize β α := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩
```

</details>

## 第5問　推移性

`SameSize α β` は二つの型に全単射が存在することです。全単射のデータと、それが存在するという命題を区別します。

二つの全単射を合成すると全単射です。`e.trans d` は d を e の後に適用します。

```lean
example {α β γ : Type*} (hab : TextII.SameSize α β) (hbc : TextII.SameSize β γ) : TextII.SameSize α γ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第一から第二への全単射と、第二から第三への全単射を順に合成する。逆写像は各逆写像を逆順に合成して得られる。したがって第一と第三の集合の間にも全単射がある。

### Lean での証明

```lean
example {α β γ : Type*} (hab : TextII.SameSize α β) (hbc : TextII.SameSize β γ) : TextII.SameSize α γ := by
  rcases hab with ⟨e⟩
  rcases hbc with ⟨d⟩
  exact ⟨e.trans d⟩
```

</details>

## 第6問　有限型：要素数の一致から濃度の一致

同じ個数の番号への全単射を使います。番号の個数を等号で書き換えてから、β への逆向きの全単射を作ります。

```lean
example {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α = Fintype.card β) : TextII.SameSize α β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
要素数が等しい二つの有限型には、同じ個数の番号を振れます。同じ番号の元同士を対応させると全単射になります。

### Lean での証明

```lean
example {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α = Fintype.card β) : TextII.SameSize α β := by
  refine ⟨(Fintype.equivFin α).trans ?_⟩
  rw [h]
  exact (Fintype.equivFin β).symm
```

</details>

## 第7問　有限型：濃度と要素数の一致

`SameSize α β` は二つの型に全単射が存在することです。全単射のデータと、それが存在するという命題を区別します。

前回の要素数の一意性と今回の濃度の一致を結び付けます。

```lean
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SameSize α β ↔ Fintype.card α = Fintype.card β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
有限型の全単射は要素数を保ち、要素数が一致すれば番号を使って全単射が作れます。有限の場合の濃度は要素数で決まります。

### Lean での証明

```lean
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SameSize α β ↔ Fintype.card α = Fintype.card β := by
  constructor
  intro h
  rcases h with ⟨e⟩
  exact Fintype.card_congr e
  intro h
  exact TextII.cardEqToSize h
```

</details>

## 第8問　単射を構造としてまとめる

`SameSize α β` は二つの型に全単射が存在することです。全単射のデータと、それが存在するという命題を区別します。

α ↪ β は写像と単射性の証明を持つ型です。全射性は要求されません。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : TextII.SizeLE α β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
入力を区別する写像とその単射性の証明を一組にまとめると、埋め込みが得られます。その存在が濃度の大小を表します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : TextII.SizeLE α β := by
  exact ⟨TextII.embeddingOfInj f hf⟩
```

</details>

## 第9問　後続写像は単射を与える

`SameSize α β` は二つの型に全単射が存在することです。全単射のデータと、それが存在するという命題を区別します。

前回の後続写像の単射性を再利用します。後続写像は0に到達しないため全射ではありません。

```lean
example : TextII.SizeLE ℕ ℕ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
後続写像は自然数を一つずつずらすため、出力が重なりません。0 を使わなくても単射による比較には十分です。

### Lean での証明

```lean
example : TextII.SizeLE ℕ ℕ := by
  exact TextII.sizeLEOfInj Nat.succ TextII.succInjective
```

</details>

## 第10問　出発点の定義

B からの写像 g で届かない点を出発点にします。f で B へ、g で A へ戻る操作を繰り返して得た集合の和を星印の集合と呼びます。

g の像に属さない元を A₀ とします。g を逆向きに利用できない元です。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStage f g 0 ↔ a ∉ Set.range g := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第 0 段階は g の像の補集合と定めた。したがって a が第 0 段階に入ることは、g(b) = a を満たす b が一つもないことと同値である。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStage f g 0 ↔ a ∉ Set.range g := by
  rfl
```

</details>

## 第11問　次の段階の定義

B からの写像 g で届かない点を出発点にします。f で B へ、g で A へ戻る操作を繰り返して得た集合の和を星印の集合と呼びます。

Aₙ₊₁ は Aₙ に f を適用してから g を適用した像です。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (n : ℕ) : TextII.sbStage f g (n + 1) = (g ∘ f) '' TextII.sbStage f g n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第 n 段階のすべての点を f で送り、続いて g で戻す。そのように得られる点の全体を次の段階と定めたので、第 n+1 段階は合成写像 g ∘ f による第 n 段階の像である。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (n : ℕ) : TextII.sbStage f g (n + 1) = (g ∘ f) '' TextII.sbStage f g n := by
  rfl
```

</details>

## 第12問　すべての段階の和集合

B からの写像 g で届かない点を出発点にします。f で B へ、g で A へ戻る操作を繰り返して得た集合の和を星印の集合と呼びます。

A* の元は少なくとも一つの段階に所属します。第8回の集合族を復習します。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStar f g ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
各段階の和集合を取っているので、そこに入るためには、少なくとも一つの段階に入ればよい。逆に和集合の任意の元について、所属する段階の番号が少なくとも一つ存在する。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStar f g ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n := by
  exact Set.mem_iUnion
```

</details>

## 第13問　A* は合成写像について閉じている

B からの写像 g で届かない点を出発点にします。f で B へ、g で A へ戻る操作を繰り返して得た集合の和を星印の集合と呼びます。

所属する段階 n を取り出し、次の段階 n+1 に移ることを証明します。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : g (f a) ∈ TextII.sbStar f g := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A* に入る元は、ある段階 Aₙ に現れます。その元に g ∘ f を施した結果は次の段階に入るので、やはり A* に属します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : g (f a) ∈ TextII.sbStar f g := by
  rcases (TextII.sbStarMem f g a).mp ha with ⟨n, hn⟩
  apply (TextII.sbStarMem f g (g (f a))).mpr
  refine ⟨n + 1, ?_⟩
  exact ⟨a, hn, rfl⟩
```

</details>

## 第14問　A* の外では g の原像が存在する

B からの写像 g で届かない点を出発点にします。f で B へ、g で A へ戻る操作を繰り返して得た集合の和を星印の集合と呼びます。

A₀ は A* の一部です。g の像に属さないと仮定すると A₀ に属するので矛盾します。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : ∃ b : β, g b = a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
g の像に入らない元はすべて最初の段階 A₀ に入ります。したがって A* の外に残った元には必ず g による原像があります。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : ∃ b : β, g b = a := by
  classical
  by_contra hr
  apply ha
  apply (TextII.sbStarMem f g a).mpr
  refine ⟨0, ?_⟩
  exact hr
```

</details>

## 第15問　条件分岐：A* の中での値

`if ha : P then ... else ...` は分岐内で条件の証明を利用できます。真の場合には `dite_eq_left` を使います。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : TextII.sbMap f g a = f a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A* の中では順方向の f を使うと決めました。この範囲の二元が同じ値に写るかは、元の f の単射性で判定できます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : TextII.sbMap f g a = f a := by
  classical
  unfold TextII.sbMap
  rw [dite_eq_left ha]
```

</details>

## 第16問　条件分岐：A* の外での値

偽の場合は g の原像を選びます。`Classical.choose_spec` により原像が条件を満たすことを得ます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : g (TextII.sbMap f g a) = a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A* の外では g の原像を選ぶため、出力に g を作用させると必ず入力が戻ります。外側の枝ではこの復元式が使えます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : g (TextII.sbMap f g a) = a := by
  classical
  unfold TextII.sbMap
  rw [dite_eq_right ha]
  exact Classical.choose_spec (TextII.sbOutsideRange f g a ha)
```

</details>

## 第17問　単射性の準備：両方とも中側

星印の集合の内側では f、外側では g の逆向きの対応を使います。入力が別々の側にあるときに衝突が起こらない理由が鍵です。

両方が A* の中にある場合、f の単射性で入力を区別できます。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∈ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
二つの入力が星印の集合の内側にあるので、どちらの出力も f によって計算される。仮定の出力の等式は f(a) = f(b) に直せる。f は単射だから a = b である。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∈ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  rw [TextII.sbInside f g a ha, TextII.sbInside f g b hb] at heq
  exact hf heq
```

</details>

## 第18問　単射性の準備：両方とも外側

両方が A* の外なら、両辺に g を適用すると元の入力に戻ります。ここでは g の単射性は不要です。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∉ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
外側の二元の出力が等しければ、両辺に g を作用させてそれぞれの入力を復元できます。したがって入力も一致します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∉ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  have h := congrArg g heq
  rw [TextII.sbOutside f g a ha, TextII.sbOutside f g b hb] at h
  exact h
```

</details>

## 第19問　単射性の核心：中側と外側の衝突はない

星印の集合の内側では f、外側では g の逆向きの対応を使います。入力が別々の側にあるときに衝突が起こらない理由が鍵です。

A* が合成写像について閉じているからこそ、異なる分岐の出力が一致することはありません。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) : TextII.sbMap f g a ≠ TextII.sbMap f g b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
内側の a と外側の b が同じ値に写ると、両辺に g を作用させて b = g (f a) です。A* の閉性から b も内側となり、矛盾します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) : TextII.sbMap f g a ≠ TextII.sbMap f g b := by
  intro heq
  rw [TextII.sbInside f g a ha] at heq
  have hab : g (f a) = b := (congrArg g heq).trans (TextII.sbOutside f g b hb)
  have hm := TextII.sbStarClosed f g a ha
  rw [hab] at hm
  exact hb hm
```

</details>

## 第20問　構成した写像は単射

二つの入力が A* に属するかで四通りに分けます。既に証明した三つの補助定理を組み合わせます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) : Function.Injective (TextII.sbMap f g) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
二点がともに星印の集合内なら f の単射性を使う。ともに外なら出力を g で戻すと入力が一致する。内と外の出力が一致すると、内の点を一往復した点が外にあることになり、集合の閉性に反する。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) : Function.Injective (TextII.sbMap f g) := by
  classical
  intro a b hab
  by_cases ha : a ∈ TextII.sbStar f g
  by_cases hb : b ∈ TextII.sbStar f g
  exact TextII.sbBothInside f g hf a b ha hb hab
  exact False.elim (TextII.sbMixed f g a b ha hb hab)
  by_cases hb : b ∈ TextII.sbStar f g
  exact False.elim (TextII.sbMixed f g b a hb ha hab.symm)
  exact TextII.sbBothOutside f g a b ha hb hab
```

</details>

## 第21問　全射性の準備：後続段階から一つ戻る

出力 b を固定して g b の場所で場合分けします。星印の集合に入るなら、出発点にはなれないので一段階戻れます。

g(b) が後続段階に属するとき、g の単射性から f(a)=b となる元を取り出せます。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (n : ℕ) (hn : g b ∈ TextII.sbStage f g (n + 1)) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
次の段階は直前の段階を g ∘ f で写した像です。そこに属する元には必ず一段前の出発点があり、その点も A* に属します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (n : ℕ) (hn : g b ∈ TextII.sbStage f g (n + 1)) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  rcases hn with ⟨a, ha, heq⟩
  refine ⟨a, ?_, ?_⟩
  exact (TextII.sbStarMem f g a).mpr ⟨n, ha⟩
  apply hg
  exact heq
```

</details>

## 第22問　全射性の準備：g(b) が中側なら一つ戻れる

g(b) は g の像なので A₀ には属せません。段階が0か後続かで場合分けし、前問の定理を使います。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
g b は g の像にあるので、最初の段階には入れません。A* に属するなら後続段階に現れ、そこから一段前の元に戻れます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  rcases (TextII.sbStarMem f g (g b)).mp hb with ⟨n, hn⟩
  cases n
  exact False.elim (hn ⟨b, rfl⟩)
  exact TextII.sbStepBackSucc f g hg b _ hn
```

</details>

## 第23問　全射性の準備：g(b) が中側の場合

出力 b を固定して g b の場所で場合分けします。星印の集合に入るなら、出発点にはなれないので一段階戻れます。

一つ前の段階から得られる a を証人とします。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
g b が内側なら、内側のある a に対して g (f a) = g b です。g の単射性で f a = b となり、内側の枝から b に届きます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  rcases TextII.sbStepBack f g hg b hb with ⟨a, ha, heq⟩
  refine ⟨a, ?_⟩
  rw [TextII.sbInside f g a ha]
  exact heq
```

</details>

## 第24問　全射性の準備：g(b) が外側の場合

出力 b を固定して g b の場所で場合分けします。星印の集合に入るなら、出発点にはなれないので一段階戻れます。

外側では a=g(b) が原像です。g の単射性で目的の等号を得ます。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∉ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
g b が外側なら、それ自身を入力に選びます。出力に g を作用させると g b に戻るので、g の単射性により出力は b です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∉ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  refine ⟨g b, ?_⟩
  apply hg
  exact TextII.sbOutside f g (g b) hb
```

</details>

## 第25問　構成した写像は全射

出力 b を固定して g b の場所で場合分けします。星印の集合に入るなら、出発点にはなれないので一段階戻れます。

g(b) が A* に属するかどうかで、二種類の証人を使い分けます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) : Function.Surjective (TextII.sbMap f g) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
b を任意に取る。g(b) が星印の集合の外なら、その点自身から b に戻れる。内なら g(b) は第 0 段階には入らないので、ある内側の点 a から一往復して得られる。g の単射性から f(a) = b である。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) : Function.Surjective (TextII.sbMap f g) := by
  classical
  intro b
  by_cases hb : g b ∈ TextII.sbStar f g
  exact TextII.sbSurjInside f g hg b hb
  exact TextII.sbSurjOutside f g hg b hb
```

</details>

## 第26問　Schröder–Bernsteinの定理

構成した写像の単射性と全射性を組み合わせます。既存の Schröder–Bernstein の定理を使わず、集合族から証明しました。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (hg : Function.Injective g) : ∃ h : α → β, Function.Bijective h := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
g の像から外れた点を出発点とし、g ∘ f を繰り返して到達できる点では f を使う。残りでは g の原像を選ぶ。前者と後者で出力が衝突せず、どの出力にも原像があることを既に示した。よってこの写像は全単射である。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (hg : Function.Injective g) : ∃ h : α → β, Function.Bijective h := by
  refine ⟨TextII.sbMap f g, ?_, ?_⟩
  exact TextII.sbInjective f g hf
  exact TextII.sbSurjective f g hg
```

</details>

## 第27問　自然数の例：A₀ は0だけ

f と g にどちらも後者写像を使うと、一往復で番号は 2 増えます。最初に届かない点から何が生成されるか調べます。

Lean の自然数は0始まりです。正の自然数の例を1だけずらしています。

```lean
example : TextII.sbStage Nat.succ Nat.succ 0 = ({0} : Set ℕ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
後続写像の像に入らない自然数は 0 だけです。したがって二つの単射に後続写像を選ぶと、最初の段階は {0} になります。

### Lean での証明

```lean
example : TextII.sbStage Nat.succ Nat.succ 0 = ({0} : Set ℕ) := by
  apply Set.ext
  intro a
  change (¬ ∃ b : ℕ, Nat.succ b = a) ↔ a = 0
  constructor
  intro h
  by_contra hn
  apply h
  exact ⟨a - 1, by omega⟩
  intro h ha
  rcases ha with ⟨b, hb⟩
  omega
```

</details>

## 第28問　自然数の例：Aₙ₊₁ の形

f と g にどちらも後者写像を使うと、一往復で番号は 2 増えます。最初に届かない点から何が生成されるか調べます。

Aₙ が2nだけからなると仮定し、二回後続写像を適用した集合を求めます。

```lean
example (n : ℕ) (ih : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ)) : TextII.sbStage Nat.succ Nat.succ (n + 1) = ({2 * (n + 1)} : Set ℕ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
後続写像を二度使うと数は 2 増えます。第 n 段階が 2n だけなら、次の段階は 2n + 2、つまり 2(n + 1) だけです。

### Lean での証明

```lean
example (n : ℕ) (ih : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ)) : TextII.sbStage Nat.succ Nat.succ (n + 1) = ({2 * (n + 1)} : Set ℕ) := by
  apply Set.ext
  intro a
  simp only [TextII.sbStage, Set.mem_image, Set.mem_singleton_iff, Function.comp_apply]
  rw [ih]
  constructor
  intro h
  rcases h with ⟨x, hx, heq⟩
  have hx' : x = 2 * n := Set.mem_singleton_iff.mp hx
  omega
  intro ha
  refine ⟨2 * n, ?_, ?_⟩
  exact Set.mem_singleton_iff.mpr rfl
  omega
```

</details>

## 第29問　自然数の例：集合族を帰納法で求める

後者写像で届かない最初の点と、一往復で増える数を思い出しましょう。`revert n` で段階の番号をゴールに戻すと、帰納法を使えます。

```lean
example (n : ℕ) : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第 0 段階は後者写像の像に入らない 0 だけからなる。第 n 段階が {2n} なら後者を二度適用した次の段階は {2n+2} である。よって第 n 段階は常に {2n} である。

### Lean での証明

```lean
example (n : ℕ) : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ) := by
  revert n
  apply TextII.natInduction
  exact TextII.succStageZero
  exact TextII.succStageStep
```

</details>

## 第30問　自然数の例：A* の元は偶数

f と g にどちらも後者写像を使うと、一往復で番号は 2 増えます。最初に届かない点から何が生成されるか調べます。

各段階が2nの一点集合であるため、その和集合は偶数全体です。

```lean
example (a : ℕ) : a ∈ TextII.sbStar Nat.succ Nat.succ ↔ ∃ n : ℕ, a = 2 * n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A* に属する数は、ある第 n 段階に属するので 2n と書けます。段階の添字 n がそのまま偶数性の証人です。

### Lean での証明

```lean
example (a : ℕ) : a ∈ TextII.sbStar Nat.succ Nat.succ ↔ ∃ n : ℕ, a = 2 * n := by
  constructor
  intro ha
  rcases (TextII.sbStarMem Nat.succ Nat.succ a).mp ha with ⟨n, hn⟩
  rw [TextII.succStageExample n] at hn
  exact ⟨n, Set.mem_singleton_iff.mp hn⟩
  intro h
  rcases h with ⟨n, hn⟩
  apply (TextII.sbStarMem Nat.succ Nat.succ a).mpr
  refine ⟨n, ?_⟩
  rw [TextII.succStageExample n]
  exact Set.mem_singleton_iff.mpr hn
```

</details>

## 第31問　自然数の例：奇数は A* の外側

f と g にどちらも後者写像を使うと、一往復で番号は 2 増えます。最初に届かない点から何が生成されるか調べます。

0始まりでは奇数は A* に属しません。

```lean
example (n : ℕ) : 2 * n + 1 ∉ TextII.sbStar Nat.succ Nat.succ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2n + 1 はどの自然数の 2 倍にもなりません。A* の元はすべて偶数なので、奇数は必ず外側の枝に進みます。

### Lean での証明

```lean
example (n : ℕ) : 2 * n + 1 ∉ TextII.sbStar Nat.succ Nat.succ := by
  intro h
  rcases (TextII.succStarEven (2 * n + 1)).mp h with ⟨k, hk⟩
  omega
```

</details>

## 第32問　自然数の例：隣り合う二数を交換する

ここでは1と2、3と4を交換します。0始まりの Lean では2nと2n+1が交換されます。

```lean
example (n : ℕ) : TextII.sbMap Nat.succ Nat.succ (2 * n) = 2 * n + 1 ∧ TextII.sbMap Nat.succ Nat.succ (2 * n + 1) = 2 * n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
偶数 2n は後続の 2n + 1 に進み、奇数 2n + 1 は直前の 2n に戻ります。構成した全単射は隣り合う二数を交換しています。

### Lean での証明

```lean
example (n : ℕ) : TextII.sbMap Nat.succ Nat.succ (2 * n) = 2 * n + 1 ∧ TextII.sbMap Nat.succ Nat.succ (2 * n + 1) = 2 * n := by
  have he : 2 * n ∈ TextII.sbStar Nat.succ Nat.succ := (TextII.succStarEven (2 * n)).mpr ⟨n, rfl⟩
  have ho := TextII.succOddOutside n
  constructor
  exact TextII.sbInside Nat.succ Nat.succ (2 * n) he
  have h := TextII.sbOutside Nat.succ Nat.succ (2 * n + 1) ho
  omega
```

</details>

## 第33問　半開区間から閉区間への単射

二つの区間を一度に全単射で結ぶ必要はありません。片方向ずつ、それぞれの終域をはみ出さない単射を用意しましょう。

半開区間の元は閉区間にも属します。包含写像の等号は値の等号を与えます。

```lean
example : Function.Injective TextII.halfToClosed := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
半開区間の元は値を変えず閉区間に移せます。異なる数は移した後も異なるので、この包含は単射です。

### Lean での証明

```lean
example : Function.Injective TextII.halfToClosed := by
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun x : TextII.ClosedInterval => x.val) hab
```

</details>

## 第34問　縮小写像の値が半開区間に属する

二つの区間を一度に全単射で結ぶ必要はありません。片方向ずつ、それぞれの終域をはみ出さない単射を用意しましょう。

閉区間の元を2で割ると0以上1未満になります。

```lean
example (x : TextII.ClosedInterval) : 0 ≤ x.val / 2 ∧ x.val / 2 < 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
0 以上 1 以下の数を半分にすると 0 以上 1/2 以下です。特に右端の 1 より真に小さいので半開区間に収まります。

### Lean での証明

```lean
example (x : TextII.ClosedInterval) : 0 ≤ x.val / 2 ∧ x.val / 2 < 1 := by
  constructor
  linarith [x.property.1]
  linarith [x.property.2]
```

</details>

## 第35問　閉区間から半開区間への単射

二つの区間を一度に全単射で結ぶ必要はありません。片方向ずつ、それぞれの終域をはみ出さない単射を用意しましょう。

2で割った値が等しければ元の値が等しいことを利用します。

```lean
example : Function.Injective TextII.closedToHalf := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
半分にした値が一致すれば、2 倍して元の値を復元できます。閉区間全体を半開区間の中に重なりなく入れられました。

### Lean での証明

```lean
example : Function.Injective TextII.closedToHalf := by
  intro a b hab
  have h : a.val / 2 = b.val / 2 := congrArg Subtype.val hab
  apply Subtype.ext
  linarith
```

</details>

## 第36問　半開区間と閉区間の濃度は等しい

二方向の単射を構成したのでこの性質を適用できます。真部分集合でも濃度が等しいことがあります。

```lean
example : TextII.SameSize TextII.HalfInterval TextII.ClosedInterval := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一方向には包含、逆方向には半分にする写像が使えます。互いに逆でなくても、二つの単射から Schröder–Bernstein の定理で全単射の存在が従います。

### Lean での証明

```lean
example : TextII.SameSize TextII.HalfInterval TextII.ClosedInterval := by
  rcases TextII.schroederBernstein _ _ TextII.halfToClosedInj TextII.closedToHalfInj with ⟨h, hh⟩
  exact ⟨Equiv.ofBijective h hh⟩
```

</details>

## 第37問　濃度の比較：反射性

濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

恒等写像の単射性を利用します。

```lean
example (α : Type*) : TextII.SizeLE α α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
恒等写像はいつでも単射です。自分と同じ型へのこの埋め込みが、濃度の比較における反射性を与えます。

### Lean での証明

```lean
example (α : Type*) : TextII.SizeLE α α := by
  apply TextII.sizeLEOfInj (id : α → α)
  intro a b h
  exact h
```

</details>

## 第38問　濃度の比較：推移性

濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

二つの単射を合成することで、濃度の大小の推移性を示します。

```lean
example {α β γ : Type*} (hab : TextII.SizeLE α β) (hbc : TextII.SizeLE β γ) : TextII.SizeLE α γ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの埋め込みを順に使っても異なる入力は区別されます。その合成が最初の型から最後の型への埋め込みになります。

### Lean での証明

```lean
example {α β γ : Type*} (hab : TextII.SizeLE α β) (hbc : TextII.SizeLE β γ) : TextII.SizeLE α γ := by
  rcases hab with ⟨f⟩
  rcases hbc with ⟨g⟩
  apply TextII.sizeLEOfInj (g ∘ f)
  exact TextII.compInjective f g f.injective g.injective
```

</details>

## 第39問　濃度の比較：反対称性に対応する性質

濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

二方向の単射から得られるのは集合の等号ではなく、濃度の一致です。

```lean
example {α β : Type*} (hab : TextII.SizeLE α β) (hba : TextII.SizeLE β α) : TextII.SameSize α β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
双方向に埋め込めれば全単射が存在します。ここで得られる等しさは濃度の一致であり、二つの型は別々のままで構いません。

### Lean での証明

```lean
example {α β : Type*} (hab : TextII.SizeLE α β) (hba : TextII.SizeLE β α) : TextII.SameSize α β := by
  rcases hab with ⟨f⟩
  rcases hba with ⟨g⟩
  rcases TextII.schroederBernstein f g f.injective g.injective with ⟨h, hh⟩
  exact ⟨Equiv.ofBijective h hh⟩
```

</details>

## 第40問　濃度の一致なら二方向の単射が存在する

濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

全単射自身と逆写像はいずれも単射です。

```lean
example {α β : Type*} (h : TextII.SameSize α β) : TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一つの全単射から、それ自身と逆写像という二つの単射を取り出せます。よって等濃なら双方向の大小関係が成立します。

### Lean での証明

```lean
example {α β : Type*} (h : TextII.SameSize α β) : TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  rcases h with ⟨e⟩
  constructor
  exact TextII.sizeLEOfInj e e.injective
  exact TextII.sizeLEOfInj e.symm e.symm.injective
```

</details>

## 第41問　濃度の一致と二方向の大小

濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

Schröder–Bernsteinの定理と逆方向を組み合わせます。

```lean
example {α β : Type*} : TextII.SameSize α β ↔ TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
等濃から双方向の単射を得るには全単射と逆写像を使います。双方向の単射から等濃に戻る向きが Schröder–Bernstein の定理です。

### Lean での証明

```lean
example {α β : Type*} : TextII.SameSize α β ↔ TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  constructor
  exact TextII.sameSizeToLE
  intro h
  exact TextII.sizeLEAntisymm h.1 h.2
```

</details>

## 第42問　有限型の大小：番号の包含写像

濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

m≤n なら `Fin m` の元は同じ番号で `Fin n` に送れます。

```lean
example {m n : ℕ} (h : m ≤ n) : Function.Injective (TextII.finInclude h) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
m ≤ n なら m 未満の番号は n 未満でもあります。番号の値をそのまま使う写像で、小さい番号の型を大きいほうに埋め込めます。

### Lean での証明

```lean
example {m n : ℕ} (h : m ≤ n) : Function.Injective (TextII.finInclude h) := by
  intro a b hab
  apply Fin.ext
  exact congrArg (fun x : Fin n => x.val) hab
```

</details>

## 第43問　有限型：要素数の大小から濃度の大小

濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

α の番号付け、番号の包含写像、β の番号付けの逆を合成します。

```lean
example {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) : TextII.SizeLE α β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの有限型に番号を振り、小さいほうの番号を大きいほうの番号として読み直します。対応する元に戻すと目的の単射になります。

### Lean での証明

```lean
example {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) : TextII.SizeLE α β := by
  apply TextII.sizeLEOfInj (fun a : α => (Fintype.equivFin β).symm (TextII.finInclude h (Fintype.equivFin α a)))
  intro a b hab
  apply (Fintype.equivFin α).injective
  apply TextII.finIncludeInj h
  apply (Fintype.equivFin β).symm.injective
  exact hab
```

</details>

## 第44問　有限型：濃度の大小と要素数の大小

濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

有限型では濃度の大小は要素数の大小と一致します。

```lean
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLE α β ↔ Fintype.card α ≤ Fintype.card β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
有限型の間の単射があれば、元を重複なく置く場所が足りていることになります。逆に要素数が足りれば、番号を利用して単射を作れます。

### Lean での証明

```lean
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLE α β ↔ Fintype.card α ≤ Fintype.card β := by
  constructor
  intro h
  rcases h with ⟨f⟩
  exact Fintype.card_le_of_injective f f.injective
  intro h
  exact TextII.cardLEToSize h
```

</details>

## 第45問　有限型：濃度の狭義不等式

濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

濃度が真に小さいとは以下であり、同じ濃度ではないことです。

```lean
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLT α β ↔ Fintype.card α < Fintype.card β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
有限型では、単射が存在し全単射は存在しないという条件は、要素数が以下で、しかも等しくないという条件に一致します。

### Lean での証明

```lean
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLT α β ↔ Fintype.card α < Fintype.card β := by
  unfold TextII.SizeLT
  rw [TextII.sizeLEIffCardLE, TextII.sameSizeIffCardEq]
  omega
```

</details>

## 第46問　正の自然数から整数への単射

第4回で導入した `PosNat` を再利用します。自然数を整数へ変換しても異なる値は同一視されません。

```lean
example : Function.Injective TextII.posToInt := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
二つの正の自然数が整数として等しいなら、元の自然数としても等しい。正であることの証明は元の区別に影響しないから、正の自然数としても等しい。したがってこの写像は単射である。

### Lean での証明

```lean
example : Function.Injective TextII.posToInt := by
  intro a b hab
  apply Subtype.ext
  change (a.val : ℤ) = (b.val : ℤ) at hab
  omega
```

</details>

## 第47問　符号化の値は正

0 以上の整数を奇数番、負の整数を偶数番に送ります。番号の偶奇から元の整数の符号を判定できることがポイントです。

非負整数は2z+1、負整数は-2zに送ります。どちらも正の整数になります。

```lean
example (z : ℤ) : 0 < TextII.intCode z := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
z が 0 以上なら符号は 2z+1 であり、1 以上になる。z が負なら符号は −2z であり、正になる。したがってどちらの場合も正の自然数に使える値が得られる。

### Lean での証明

```lean
example (z : ℤ) : 0 < TextII.intCode z := by
  by_cases hz : 0 ≤ z
  unfold TextII.intCode
  rw [ite_eq_left hz]
  omega
  unfold TextII.intCode
  rw [ite_eq_right hz]
  omega
```

</details>

## 第48問　整数の符号化は単射

0 以上の整数を奇数番、負の整数を偶数番に送ります。番号の偶奇から元の整数の符号を判定できることがポイントです。

同符号なら線形等式から入力の一致を導き、異符号なら奇数と偶数の一致から矛盾を導きます。

```lean
example : Function.Injective TextII.intCode := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
符号が奇数なら元の整数は 0 以上、偶数なら負である。符号が等しい二つの入力には同じ式が使われている。その式は 2z+1 か −2z であり、いずれも等号から入力の一致が従う。

### Lean での証明

```lean
example : Function.Injective TextII.intCode := by
  intro a b hab
  by_cases ha : 0 ≤ a
  by_cases hb : 0 ≤ b
  simp only [TextII.intCode, ite_eq_left ha, ite_eq_left hb] at hab
  omega
  simp only [TextII.intCode, ite_eq_left ha, ite_eq_right hb] at hab
  omega
  by_cases hb : 0 ≤ b
  simp only [TextII.intCode, ite_eq_right ha, ite_eq_left hb] at hab
  omega
  simp only [TextII.intCode, ite_eq_right ha, ite_eq_right hb] at hab
  omega
```

</details>

## 第49問　型変換で値は失われない

`Int.toNat` は負の整数に適用すると0になります。今回は符号化した値が正なので元に戻せます。

```lean
example (z : ℤ) : ((TextII.intCode z).toNat : ℤ) = TextII.intCode z := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
負の整数を自然数に変換すると 0 になるが、今回の符号は常に正である。したがって符号を自然数にしてから整数に戻すと、元の符号がそのまま得られる。

### Lean での証明

```lean
example (z : ℤ) : ((TextII.intCode z).toNat : ℤ) = TextII.intCode z := by
  exact Int.toNat_of_nonneg (le_of_lt (TextII.intCodePos z))
```

</details>

## 第50問　自然数に変換しても正

0 以上の整数を奇数番、負の整数を偶数番に送ります。番号の偶奇から元の整数の符号を判定できることがポイントです。

正の整数を自然数に変換しても値が正であることを示し、`PosNat` を構成する準備をします。

```lean
example (z : ℤ) : 0 < (TextII.intCode z).toNat := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
符号を自然数に移した値が 0 なら、整数に戻しても 0 になる。一方、戻した値は元の正の符号に等しい。ゆえに自然数に移した値も正である。

### Lean での証明

```lean
example (z : ℤ) : 0 < (TextII.intCode z).toNat := by
  have hp := TextII.intCodePos z
  have hc := TextII.intCodeCast z
  omega
```

</details>

## 第51問　正の自然数の値を整数で読む

0 以上の整数を奇数番、負の整数を偶数番に送ります。番号の偶奇から元の整数の符号を判定できることがポイントです。

`PosNat` と整数の間の型変換を補助定理としてまとめます。

```lean
example (z : ℤ) : ((TextII.intToPos z).val : ℤ) = TextII.intCode z := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
正の自然数としての出力から正値の証明を取り去ると、符号を自然数に変換した値が残る。符号は正なので、これを整数で読めば元の符号に一致する。

### Lean での証明

```lean
example (z : ℤ) : ((TextII.intToPos z).val : ℤ) = TextII.intCode z := by
  exact TextII.intCodeCast z
```

</details>

## 第52問　整数から正の自然数への単射

0 以上の整数を奇数番、負の整数を偶数番に送ります。番号の偶奇から元の整数の符号を判定できることがポイントです。

符号化自体の単射性と、自然数への変換によって情報が失われないことを組み合わせます。

```lean
example : Function.Injective TextII.intToPos := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
正の自然数としての出力が一致したとする。その値を整数で読めば二つの符号が一致する。整数の符号化の単射性から元の二つの整数は等しい。

### Lean での証明

```lean
example : Function.Injective TextII.intToPos := by
  intro a b hab
  have h := congrArg (fun x : TextII.PosNat => (x.val : ℤ)) hab
  rw [TextII.intToPosCast a, TextII.intToPosCast b] at h
  exact TextII.intCodeInj h
```

</details>

## 第53問　自然数と整数の濃度は等しい

二方向の単射から濃度の一致を導きます。指定通り Schröder–Bernstein の定理を利用します。

```lean
example : TextII.SameSize TextII.PosNat ℤ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
正の自然数はそのまま整数に埋め込める。逆向きには、整数を符号に応じて正の奇数と偶数に振り分ける単射がある。両方向に単射があるので Schröder–Bernstein の定理により全単射が存在する。

### Lean での証明

```lean
example : TextII.SameSize TextII.PosNat ℤ := by
  apply TextII.sizeLEAntisymm
  exact TextII.sizeLEOfInj TextII.posToInt TextII.posToIntInj
  exact TextII.sizeLEOfInj TextII.intToPos TextII.intToPosInj
```

</details>
