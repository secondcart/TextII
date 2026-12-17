# 第29回　発展演習：可算性と濃度

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

[第20回「非可算集合」](world20.md) の後に取り組めます。[第28回「基本演習」](world28.md) は数の構成と同型も含む総合復習なので、先に解く必要はありません。

全37問。商型から像への全単射や実数平面と実数直線の等濃性を証明することが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World29Supplement.lean)

## 第1問　直積の成分を組み替える

直積に二点が入っていれば、その第一成分と第二成分を取り替えた点も入ります。この性質を持たない集合を探すと全射性の反例が得られます。

直積の元は成分を独立に選び直しても所属します。

```lean
example {α β : Type*} (S : Set α) (T : Set β) (a a' : α) (b b' : β) (h : (a,b) ∈ S ×ˢ T) (h' : (a',b') ∈ S ×ˢ T) : (a,b') ∈ S ×ˢ T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
直積では第一成分と第二成分の所属条件が独立です。一組目の第一成分と二組目の第二成分を合わせても、二条件は保たれます。

### Lean での証明

```lean
example {α β : Type*} (S : Set α) (T : Set β) (a a' : α) (b b' : β) (h : (a,b) ∈ S ×ˢ T) (h' : (a',b') ∈ S ×ˢ T) : (a,b') ∈ S ×ˢ T := by
  exact ⟨h.1, h'.2⟩
```

</details>

## 第2問　対角二点の所属

直積に二点が入っていれば、その第一成分と第二成分を取り替えた点も入ります。この性質を持たない集合を探すと全射性の反例が得られます。

`false` は0、`true` は1に対応します。

```lean
example : (false,false) ∈ TextII.diagonalTwo ∧ (true,true) ∈ TextII.diagonalTwo := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの成分が一致するという条件は `(false, false)` でも `(true, true)` でも満たされます。両方が対角集合に入ります。

### Lean での証明

```lean
example : (false,false) ∈ TextII.diagonalTwo ∧ (true,true) ∈ TextII.diagonalTwo := by
  simp [TextII.diagonalTwo]
```

</details>

## 第3問　対角集合に交差する点はない

直積に二点が入っていれば、その第一成分と第二成分を取り替えた点も入ります。この性質を持たない集合を探すと全射性の反例が得られます。

直積なら存在するはずの交差点を調べます。

```lean
example : (false,true) ∉ TextII.diagonalTwo := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`(false, true)` では成分が一致しないので、対角集合に入りません。直積なら可能な成分の組み替えが、対角集合では失敗します。

### Lean での証明

```lean
example : (false,true) ∉ TextII.diagonalTwo := by
  simp [TextII.diagonalTwo]
```

</details>

## 第4問　直積を作る写像は一般には全射でない

直積に二点が入っていれば、その第一成分と第二成分を取り替えた点も入ります。この性質を持たない集合を探すと全射性の反例が得られます。

全射でないことを示すには、一つ到達できない集合を見つければ十分です。

```lean
example : ¬ Function.Surjective (TextII.productMap (α := Bool) (β := Bool)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
対角上にある二点だけの集合を取る。これが直積なら、二点の第一成分と第二成分を入れ替えて得られる点も入る。しかし交差した点は対角上にない。よってこの集合は像に入らない。

### Lean での証明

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

</details>

## 第5問　片方が一元集合なら全射になる

一般には全射でないという主張は、すべての場合で全射でないという主張ではありません。空の型の場合も全射です。

```lean
example (β : Type*) : Function.Surjective (TextII.productMap (α := Unit) (β := β)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第一成分が一通りなら、どの部分集合も第二成分の候補を集めるだけで復元できます。第一成分の全体集合とその候補の直積です。

### Lean での証明

```lean
example (β : Type*) : Function.Surjective (TextII.productMap (α := Unit) (β := β)) := by
  intro C
  refine ⟨(Set.univ, {b : β | ((), b) ∈ C}), ?_⟩
  apply Set.ext
  intro p
  rcases p with ⟨a,b⟩
  cases a
  simp only [TextII.productMap, Set.mem_prod, Set.mem_ofPred_eq]
  simp
```

</details>

## 第6問　商型の代表元に対する計算規則

同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

第16ワールドで定義した `descend` と `projection` を再利用します。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
商上の写像をある代表元の類に適用すると、もとの写像を代表元に適用した値になります。この式で商上の等号を元の型に戻せます。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  rfl
```

</details>

## 第7問　商型上の単射性から同値関係を得る

同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

写像が同じ値を取る元を同値類で区別できないことを示します。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Injective (TextII.descend s f h)) : ∀ a b : α, f a = f b → s.r a b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
出力の等しい二元を商に送れば、誘導写像での値も一致します。誘導写像が単射なら類が等しく、したがって代表元は同値です。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Injective (TextII.descend s f h)) : ∀ a b : α, f a = f b → s.r a b := by
  intro a b hab
  have he : TextII.descend s f h (TextII.projection s a) = TextII.descend s f h (TextII.projection s b) := hab
  have hq := hf he
  exact Quotient.exact hq
```

</details>

## 第8問　同じ値なら同値という条件から単射性

このゲームの `Quotient.inductionOn` による証明と同じく代表元を取ります。ゲームでは既習の商写像の全射性を利用します。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : ∀ a b : α, f a = f b → s.r a b) : Function.Injective (TextII.descend s f h) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの類の代表元を取り、誘導写像の値の一致をもとの写像の値の一致に戻します。仮定から代表元は同値なので二つの類は等しくなります。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : ∀ a b : α, f a = f b → s.r a b) : Function.Injective (TextII.descend s f h) := by
  intro x y hxy
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rcases TextII.projectionSurjective s y with ⟨b,hb⟩
  rw [← ha, ← hb] at hxy
  rw [← ha, ← hb]
  exact Quotient.sound (hf a b hxy)
```

</details>

## 第9問　商型上の単射性の必要十分条件

同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

well-definedness と単射性の条件を区別しましょう。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Injective (TextII.descend s f h) ↔ (∀ a b : α, f a = f b → s.r a b) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
商上の写像が単射なら、等しい値を持つ二元の同値類は等しいから代表元は同値である。逆に同じ値なら同値と仮定すると、像が等しい二つの類の代表元は同値なので類が一致し、単射性が従う。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Injective (TextII.descend s f h) ↔ (∀ a b : α, f a = f b → s.r a b) := by
  constructor
  exact TextII.descendInjForward s f h
  exact TextII.descendInjBackward s f h
```

</details>

## 第10問　商型上の全射性から元の全射性

同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

商写像そのものは常に全射です。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective (TextII.descend s f h)) : Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
誘導写像で指定された値に写る類を取り、その代表元を一つ選びます。その代表元がもとの写像で同じ値を与える原像になります。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective (TextII.descend s f h)) : Function.Surjective f := by
  intro y
  rcases hf y with ⟨x,hx⟩
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rw [← ha] at hx
  exact ⟨a,hx⟩
```

</details>

## 第11問　商型上の全射性の必要十分条件

同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

商型に移っても写像が到達する値は変わりません。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Surjective (TextII.descend s f h) ↔ Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
商上の写像が全射なら、任意の出力に対して原像となる類の代表元を選べば元の写像の原像になる。逆に元の写像の原像があれば、その同値類が商上の原像である。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Surjective (TextII.descend s f h) ↔ Function.Surjective f := by
  constructor
  exact TextII.descendSurjForward s f h
  exact TextII.descendSurjective s f h
```

</details>

## 第12問　商型を経由しても像は変わらない

同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

全射性の同値より強い、像そのものの一致を確認します。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Set.range (TextII.descend s f h) = Set.range f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
代表元を類に送っても値は同じで、逆に各類には代表元があります。したがって商を通す前後で実現できる出力の集合は変わりません。

### Lean での証明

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

</details>

## 第13問　像の元の等号からファイバーの同値関係

同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

同じ値に写る元を同一視する関係です。

```lean
example {α β : Type*} (f : α → β) (a b : α) (h : TextII.toRange f a = TextII.toRange f b) : (TextII.fiberSetoid f).r a b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
像の元として一致すれば、その値である二つの出力は等しくなります。これは二つの入力が同じファイバーに属するという条件です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (a b : α) (h : TextII.toRange f a = TextII.toRange f b) : (TextII.fiberSetoid f).r a b := by
  exact congrArg (fun y : Set.range f => y.val) h
```

</details>

## 第14問　単射条件を使って商型から像への単射を再構成

同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

第16ワールドの定理を今回の一般的な単射条件で再構成します。

```lean
example {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
像で同じ値を取る入力は同じ類になります。したがって入力をファイバーごとにまとめた後には、異なる類が同じ像の元に写ることはありません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  apply (TextII.descendInjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  intro a b h
  exact TextII.reviewRangeFiber f a b h
```

</details>

## 第15問　全射条件を使って商型から像への全射を再構成

同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

像の元には定義によって原像が存在します。

```lean
example {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
像の各元にはもとの型で原像があります。その原像の類を選べば商を通しても目的の元に届くため、誘導写像は全射です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  apply (TextII.descendSurjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  exact TextII.toRangeSurjective f
```

</details>

## 第16問　商型から像への全単射

同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

今後の商群や商環における同型定理の考え方につながります。

```lean
example {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
f の値が一致することを同値関係に用いたので、同じ出力を持つ二つの類は等しい。また終域を f の像に取ったので、各元には原像があり、その類が商上の原像になる。よって全単射である。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  constructor
  exact TextII.reviewQuotientRangeInj f
  exact TextII.reviewQuotientRangeSurj f
```

</details>

## 第17問　商型と像の全単射は代表元の値を保つ

同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

ここでの同型は集合としての全単射を指します。

```lean
example {α β : Type*} (f : α → β) (a : α) : (TextII.quotientRangeEquiv f (TextII.projection (TextII.fiberSetoid f) a)).val = f a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
全単射にまとめた後も、a の類を写した値は f a のままです。抽象的な等濃に加えて、各入力がどこへ移るかも特定できました。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (a : α) : (TextII.quotientRangeEquiv f (TextII.projection (TextII.fiberSetoid f) a)).val = f a := by
  rfl
```

</details>

## 第18問　有限列から有限集合への写像は全射

有限部分集合は元を順に並べて有限列にできます。順番を忘れる写像が全射になることと、重複を除いた集合への対応が単射になることを使い分けます。

二進符号化・有限0–1列への単射とは別に、講座では有限列からの全射を利用します。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example (α : Type*) : Function.Surjective (TextII.listToFiniteSet (α := α)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
有限集合の元をリストに並べ、もう一度有限集合に変換すると元に戻ります。このリストを原像に取れるので変換は全射です。

### Lean での証明

```lean
example (α : Type*) : Function.Surjective (TextII.listToFiniteSet (α := α)) := by
  classical
  intro S
  refine ⟨S.toList, ?_⟩
  exact Finset.toList_toFinset S
```

</details>

## 第19問　可算型の有限列全体は可算

有限部分集合は元を順に並べて有限列にできます。順番を忘れる写像が全射になることと、重複を除いた集合への対応が単射になることを使い分けます。

各長さに分ける可算和の議論を思い出しましょう。

```lean
example (α : Type*) [Countable α] : Countable (List α) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
長さを一つ固定した有限列は、可算型の有限個の直積で表せます。長さは自然数で尽くせるため、すべての有限列を合わせても可算です。

### Lean での証明

```lean
example (α : Type*) [Countable α] : Countable (List α) := by
  infer_instance
```

</details>

## 第20問　可算型の有限集合全体は可算

有限部分集合は元を順に並べて有限列にできます。順番を忘れる写像が全射になることと、重複を除いた集合への対応が単射になることを使い分けます。

有限列と有限集合では重複や順番の扱いが違います。

```lean
example (α : Type*) [Countable α] : Countable (Finset α) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
可算な有限列の全体から、順序や重複を忘れてすべての有限集合を得られます。全射の像は可算なので、有限集合の全体も可算です。

### Lean での証明

```lean
example (α : Type*) [Countable α] : Countable (Finset α) := by
  letI : Countable (List α) := TextII.reviewListCountable α
  exact (TextII.listToFiniteSetSurj α).countable
```

</details>

## 第21問　有限集合への変換で元の集合を復元する

有限部分集合は元を順に並べて有限列にできます。順番を忘れる写像が全射になることと、重複を除いた集合への対応が単射になることを使い分けます。

変換で所属情報が失われないことを確認します。

```lean
example {α : Type*} (S : TextII.FiniteSubsets α) : (TextII.finiteSubsetToFinset S : Set α) = S.val := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
有限部分集合を有限集合のデータに直し、再び集合として読んでも、各元の所属は変わりません。外延性からもとの集合が復元されます。

### Lean での証明

```lean
example {α : Type*} (S : TextII.FiniteSubsets α) : (TextII.finiteSubsetToFinset S : Set α) = S.val := by
  exact Set.Finite.coe_toFinset S.property
```

</details>

## 第22問　有限部分集合から有限集合への変換は単射

有限部分集合は元を順に並べて有限列にできます。順番を忘れる写像が全射になることと、重複を除いた集合への対応が単射になることを使い分けます。

変換の単射性は元の情報が復元できることから従います。

```lean
example (α : Type*) : Function.Injective (TextII.finiteSubsetToFinset (α := α)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
変換後の有限集合が等しければ、集合に戻した結果も一致します。復元できることから、変換の途中で異なる有限部分集合が混ざらないと分かります。

### Lean での証明

```lean
example (α : Type*) : Function.Injective (TextII.finiteSubsetToFinset (α := α)) := by
  intro S T h
  apply Subtype.ext
  have he := congrArg (fun U : Finset α => (U : Set α)) h
  rw [TextII.finiteSubsetRoundtrip S, TextII.finiteSubsetRoundtrip T] at he
  exact he
```

</details>

## 第23問　有限部分集合全体は可算

有限部分集合は元を順に並べて有限列にできます。順番を忘れる写像が全射になることと、重複を除いた集合への対応が単射になることを使い分けます。

有限集合の場合も可算無限集合の場合も含む証明です。

```lean
example (α : Type*) [Countable α] : Countable (TextII.FiniteSubsets α) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
可算な型の有限列全体は可算である。順番と重複を忘れればすべての有限集合が得られるので、その全体も可算である。有限部分集合をこの有限集合の型へ単射で送れるから、有限部分集合全体も可算である。

### Lean での証明

```lean
example (α : Type*) [Countable α] : Countable (TextII.FiniteSubsets α) := by
  letI : Countable (Finset α) := TextII.reviewFinsetCountable α
  exact (TextII.finiteSubsetToFinsetInj α).countable
```

</details>

## 第24問　実数直線から実数平面への単射

有理数に番号を付け、実数と各有理数の大小を二値列に記録します。二つの異なる実数の間には有理数があるので、ある番号で二列に違いが現れます。

まず簡単な方向の単射を構成します。

```lean
example : Function.Injective TextII.lineToPlane := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
実数 x を平面の点 (x, 0) に送ります。第一成分から x をそのまま読めるため、この写像は単射です。

### Lean での証明

```lean
example : Function.Injective TextII.lineToPlane := by
  intro x y h
  exact congrArg (fun p : ℝ × ℝ => p.1) h
```

</details>

## 第25問　有理数の列挙の存在

有理数に番号を付け、実数と各有理数の大小を二値列に記録します。二つの異なる実数の間には有理数があるので、ある番号で二列に違いが現れます。

列挙には重複があっても構いません。必要なのはすべての有理数が現れることです。

```lean
example : ∃ e : ℕ → ℚ, Function.Surjective e := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
有理数は空でない可算集合なので、自然数からの全射で列挙できます。同じ有理数が何度も現れても、後の比較には支障がありません。

### Lean での証明

```lean
example : ∃ e : ℕ → ℚ, Function.Surjective e := by
  exact (TextII.countableIffEnumeration ℚ).mp TextII.rationalsCountable
```

</details>

## 第26問　選んだ有理数の列挙は全射

有理数に番号を付け、実数と各有理数の大小を二値列に記録します。二つの異なる実数の間には有理数があるので、ある番号で二列に違いが現れます。

この選び方は一般に計算可能な列挙アルゴリズムを与えません。

```lean
example : Function.Surjective TextII.ratEnum := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
列挙の存在から選んだ写像は、すべての有理数を値に持つという性質を備えています。任意の有理数を指定してその番号を取り出せます。

### Lean での証明

```lean
example : Function.Surjective TextII.ratEnum := by
  exact Classical.choose_spec TextII.reviewRatEnumeration
```

</details>

## 第27問　異なる実数の間に現れる列挙の添字

有理数に番号を付け、実数と各有理数の大小を二値列に記録します。二つの異なる実数の間には有理数があるので、ある番号で二列に違いが現れます。

有理数の稠密性は本問が使用を認めている定理です。

```lean
example {x y : ℝ} (hxy : x < y) : ∃ n : ℕ, x < (TextII.ratEnum n : ℝ) ∧ (TextII.ratEnum n : ℝ) < y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x < y なら稠密性によりその間に有理数があります。列挙の全射性でその番号を取ると、x と y を見分ける比較位置が見つかります。

### Lean での証明

```lean
example {x y : ℝ} (hxy : x < y) : ∃ n : ℕ, x < (TextII.ratEnum n : ℝ) ∧ (TextII.ratEnum n : ℝ) < y := by
  rcases exists_rat_btwn hxy with ⟨q,hx,hy⟩
  rcases TextII.ratEnumSurj q with ⟨n,hn⟩
  refine ⟨n, ?_⟩
  rw [hn]
  exact ⟨hx,hy⟩
```

</details>

## 第28問　比較条件が偽ならビットは0

有理数に番号を付け、実数と各有理数の大小を二値列に記録します。二つの異なる実数の間には有理数があるので、ある番号で二列に違いが現れます。

ここでは `false` が数学の0に対応します。

```lean
example (x : ℝ) (n : ℕ) (h : ¬ (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = false := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第 n 番の有理数が x より小さくなければ比較結果は `false` です。x とその有理数が等しい場合もこちらに入ります。

### Lean での証明

```lean
example (x : ℝ) (n : ℕ) (h : ¬ (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = false := by
  simp [TextII.psi, h]
```

</details>

## 第29問　比較条件が真ならビットは1

有理数に番号を付け、実数と各有理数の大小を二値列に記録します。二つの異なる実数の間には有理数があるので、ある番号で二列に違いが現れます。

ここでは `true` が数学の1に対応します。

```lean
example (x : ℝ) (n : ℕ) (h : (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = true := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第 n 番の有理数が x より小さいときは `true` を記録します。`true` の位置を集めると x より小さい有理数の番号が分かります。

### Lean での証明

```lean
example (x : ℝ) (n : ℕ) (h : (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = true := by
  simp [TextII.psi, h]
```

</details>

## 第30問　異なる実数は比較列で区別できる

有理数に番号を付け、実数と各有理数の大小を二値列に記録します。二つの異なる実数の間には有理数があるので、ある番号で二列に違いが現れます。

稠密性によって、異なる実数を必ず区別できる有理数が見つかります。

```lean
example {x y : ℝ} (hxy : x < y) : TextII.psi x ≠ TextII.psi y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x と y の間にある有理数を使うと、小さいほうとの比較は `false`、大きいほうとの比較は `true` です。その一か所で二つの列を区別できます。

### Lean での証明

```lean
example {x y : ℝ} (hxy : x < y) : TextII.psi x ≠ TextII.psi y := by
  intro h
  rcases TextII.ratIndexBetween hxy with ⟨n,hx,hy⟩
  have hb : TextII.psi x n = TextII.psi y n := congrArg (fun s : TextII.BitSeq => s n) h
  have h0 := TextII.psiBitFalse x n (not_lt_of_ge (le_of_lt hx))
  have h1 := TextII.psiBitTrue y n hy
  exact Bool.noConfusion (h0.symm.trans (hb.trans h1))
```

</details>

## 第31問　実数から無限0–1列への単射

有理数に番号を付け、実数と各有理数の大小を二値列に記録します。二つの異なる実数の間には有理数があるので、ある番号で二列に違いが現れます。

全順序の三分律を利用して単射性を示します。

```lean
example : Function.Injective TextII.psi := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
実数が異なれば、大小のどちらの向きでも二つの列が異なることを示せます。したがって比較結果が全成分で一致すれば、元の実数も一致します。

### Lean での証明

```lean
example : Function.Injective TextII.psi := by
  intro x y h
  rcases lt_trichotomy x y with hlt | heq | hgt
  exact False.elim (TextII.psiNeOfLt hlt h)
  exact heq
  exact False.elim (TextII.psiNeOfLt hgt h.symm)
```

</details>

## 第32問　偶数添字から第一の列を復元する

二本の二値列を偶数番目と奇数番目に交互に置きます。どちらも取り出せることを確認してから、三進符号で一本の実数に移します。

Leanの添字は0から始まるので第一の列は偶数添字です。

```lean
example (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n) = p.1 n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
交互に並べた列の偶数位置 2n には第一の列の第 n 成分があります。偶数位置だけを順にたどれば第一の列が復元できます。

### Lean での証明

```lean
example (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n) = p.1 n := by
  have hm : (2 * n) % 2 = 0 := by omega
  have hd : (2 * n) / 2 = n := by omega
  simp [TextII.interleave, hm, hd]
```

</details>

## 第33問　奇数添字から第二の列を復元する

二本の二値列を偶数番目と奇数番目に交互に置きます。どちらも取り出せることを確認してから、三進符号で一本の実数に移します。

第二の列は奇数添字から復元します。

```lean
example (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n + 1) = p.2 n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
奇数位置 2n + 1 には第二の列の第 n 成分を置きました。奇数位置を読み取ることで、第一の列と混ぜた後でも第二の列を復元できます。

### Lean での証明

```lean
example (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n + 1) = p.2 n := by
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  simp [TextII.interleave, hm, hd]
```

</details>

## 第34問　無限列の交互配置は単射

二本の二値列を偶数番目と奇数番目に交互に置きます。どちらも取り出せることを確認してから、三進符号で一本の実数に移します。

順序対の外延性と関数の外延性を組み合わせます。

```lean
example : Function.Injective TextII.interleave := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
交互配置した二列が一致すれば、偶数位置同士も奇数位置同士も一致します。それぞれから元の列が復元できるので、入力の組も同じです。

### Lean での証明

```lean
example : Function.Injective TextII.interleave := by
  intro p q h
  apply Prod.ext
  funext n
  have he := congrFun h (2 * n)
  rw [TextII.interleaveEven p n, TextII.interleaveEven q n] at he
  exact he
  funext n
  have he := congrFun h (2 * n + 1)
  rw [TextII.interleaveOdd p n, TextII.interleaveOdd q n] at he
  exact he
```

</details>

## 第35問　二つの実数を比較列の組へ送る単射

二本の二値列を偶数番目と奇数番目に交互に置きます。どちらも取り出せることを確認してから、三進符号で一本の実数に移します。

各成分の単射性から直積上の写像の単射性を得ます。

```lean
example : Function.Injective TextII.psiPair := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
平面の二座標を別々に比較列へ移します。どちらの座標もその列から一意に決まるため、列の組から元の点を区別できます。

### Lean での証明

```lean
example : Function.Injective TextII.psiPair := by
  intro p q h
  apply Prod.ext
  apply TextII.psiInj
  exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.1) h
  apply TextII.psiInj
  exact congrArg (fun r : TextII.BitSeq × TextII.BitSeq => r.2) h
```

</details>

## 第36問　実数平面から実数直線への単射

三進級数の収束性と単射性は第20ワールドで既に証明しました。新たに仮定する必要はありません。

```lean
example : Function.Injective TextII.planeToLine := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二座標を比較列にし、交互に並べ、その一列を三進符号で実数に送ります。三つの操作はすべて単射なので、合成しても異なる点を区別できます。

### Lean での証明

```lean
example : Function.Injective TextII.planeToLine := by
  intro p q h
  apply TextII.psiPairInj
  apply TextII.interleaveInj
  apply TextII.ternaryInj
  exact h
```

</details>

## 第37問　実数平面と実数直線の濃度は等しい

二本の二値列を偶数番目と奇数番目に交互に置きます。どちらも取り出せることを確認してから、三進符号で一本の実数に移します。

実数平面と直線の濃度が同じという主張であり、位相や次元が等しいとは主張していません。

```lean
example : Nonempty ((ℝ × ℝ) ≃ ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
各実数を、有理数との大小を記録する二値列に移す。有理数の稠密性により異なる実数は区別できる。二列を交互に並べて三進符号を取れば平面から直線への単射となる。逆向きには x を (x,0) に送ればよく、両方向の単射から全単射を得る。

### Lean での証明

```lean
example : Nonempty ((ℝ × ℝ) ≃ ℝ) := by
  rcases TextII.schroederBernstein _ _ TextII.planeToLineInj TextII.lineToPlaneInj with ⟨g,hg⟩
  exact ⟨Equiv.ofBijective g hg⟩
```

### 途中結果に名前を付ける場合

二つの単射に Schröder–Bernstein の定理を適用すると、全単射が存在すると分かります。`hbij` はその存在の証明です。`rcases` で写像 `g` と全単射性 `hg` を取り出すと、`Equiv.ofBijective` が使えます。

上の証明の `rcases` の一行を、次の二行に置き換えられます。

```lean
have hbij := TextII.schroederBernstein _ _ TextII.planeToLineInj TextII.lineToPlaneInj
rcases hbij with ⟨g, hg⟩
```

</details>
