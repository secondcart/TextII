# 第18回　濃度と全単射

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全53問。半開区間 `[0, 1)` に右端の 1 を加えると、点の数は増えるでしょうか。二方向の単射から全単射を作る Schröder–Bernstein の定理を証明し、この問いに答えます。

第26・36・53問では、Lean の模範解答と紙の課題の解答例を別々に開けます。[補助教材](../Test/World18Supplement.lean) では、構成した写像の値や整数との直接の対応を調べ、`#print axioms` で公理への依存も確認できます。

## 第1問　濃度の一致の定義

第17回では、正の自然数全体と正の偶数全体を一対一に対応させました。二つの集合の元が違っても「同じ大きさ」と言えるのはなぜでしょうか。

```lean
example {α β : Type*} : TextII.SameSize α β ↔ Nonempty (α ≃ β) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
対応を一つでも作れれば、二つの型は同じ濃度です。`α ≃ β` は逆写像も含む対応の型で、`Nonempty (α ≃ β)` はそのような対応が存在するという命題です。

### Lean での証明

```lean
example {α β : Type*} : TextII.SameSize α β ↔ Nonempty (α ≃ β) := by
  rfl
```

</details>

## 第2問　全単射の存在と全単射性

第1問の `α ≃ β` と第14回の `Function.Bijective f` をどう結び付けられますか。どちらの向きで逆写像を作る必要があるか考えましょう。

```lean
example {α β : Type*} : TextII.SameSize α β ↔ ∃ f : α → β, Function.Bijective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
逆写像付きの対応 e があれば、`e.bijective` で全単射性が分かります。逆方向では、各出力の原像がただ一つあることから逆写像を作ります。Lean では `Equiv.ofBijective` が古典的選択を使ってこの操作を行います。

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

どんな型でも、自分自身との間に全単射を作れますか。空の型にも同じ方法が使えるか考えましょう。

```lean
example (α : Type*) : TextII.SameSize α α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
各元をそのまま自分に送る恒等写像は、自分自身を逆写像に持ちます。空の型でもこの規則で全単射が作れるので、濃度の一致は反射的です。

### Lean での証明

```lean
example (α : Type*) : TextII.SameSize α α := by
  exact ⟨Equiv.refl α⟩
```

</details>

## 第4問　対称性

第3問では出発点と行き先が同じでした。異なる二つの型を結ぶ対応では、向きを逆にするために何を使えますか。

```lean
example {α β : Type*} (h : TextII.SameSize α β) : TextII.SameSize β α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
α から β への全単射があれば、その逆写像は β から α への全単射です。したがって濃度の一致は対称的です。

### Lean での証明

```lean
example {α β : Type*} (h : TextII.SameSize α β) : TextII.SameSize β α := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩
```

</details>

## 第5問　推移性

α と β、β と γ の濃度がそれぞれ一致しています。中間の型 β を通って α の元を γ の元に対応させるには、どちらの写像を先に使いますか。

```lean
example {α β γ : Type*} (hab : TextII.SameSize α β) (hbc : TextII.SameSize β γ) : TextII.SameSize α γ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
全単射 e で α から β へ、次に全単射 d で β から γ へ送ります。帰りは d の逆写像、e の逆写像の順です。これで両方向に戻れるので合成も全単射です。Lean ではこの順の合成を `e.trans d` と書きます。

### Lean での証明

```lean
example {α β γ : Type*} (hab : TextII.SameSize α β) (hbc : TextII.SameSize β γ) : TextII.SameSize α γ := by
  rcases hab with ⟨e⟩
  rcases hbc with ⟨d⟩
  exact ⟨e.trans d⟩
```

</details>

## 第6問　有限型：要素数の一致から濃度の一致

二つの有限型に同じ個数の番号を振ったとき、同じ番号の元どうしを結べますか。第17回の `Fintype.equivFin` で元を番号に移す向きを確かめましょう。

```lean
example {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α = Fintype.card β) : TextII.SameSize α β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
α の元を番号に変え、要素数の等式で番号の範囲をそろえ、その番号に対応する β の元に送ります。`Fintype.equivFin` は古典的選択を使って番号付けを一つ選びます。

### Lean での証明

```lean
example {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α = Fintype.card β) : TextII.SameSize α β := by
  refine ⟨(Fintype.equivFin α).trans ?_⟩
  rw [h]
  exact (Fintype.equivFin β).symm
```

</details>

## 第7問　有限型：濃度と要素数の一致

第6問で、要素数の一致から全単射を得ました。逆向きに全単射から要素数の一致を読むには、第17回第18問のどの定理が使えますか。

```lean
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SameSize α β ↔ Fintype.card α = Fintype.card β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
全単射 e があれば `Fintype.card_congr e` で要素数が一致します。逆に、要素数が一致すれば第6問で同じ番号の元を対応させられます。有限型では、濃度の一致と要素数の一致は同じ条件です。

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

全単射を求める代わりに、出力の重複だけを禁止すると、どちらの型の方が大きいと言えますか。`α ↪ β` は写像とその単射性をまとめた型です。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : TextII.SizeLE α β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
α の元を重ならないように β に置ければ、α の濃度は β の濃度以下です。`TextII.SizeLE α β` はこの埋め込みの存在を表します。さらに濃度が等しくないとき、`TextII.SizeLT α β` と書きます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : TextII.SizeLE α β := by
  exact ⟨TextII.embeddingOfInj f hf⟩
```

</details>

## 第9問　後続写像は単射を与える

第17回第44・45問の後続写像は全射ではありませんでした。第8問の比較に使うには、何が分かっていれば十分ですか。

```lean
example : TextII.SizeLE ℕ ℕ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
後続写像で異なる入力は異なる出力に移ります。出力に 0 が現れなくても、自然数全体から自然数全体への単射として使えます。

### Lean での証明

```lean
example : TextII.SizeLE ℕ ℕ := by
  exact TextII.sizeLEOfInj Nat.succ TextII.succInjective
```

</details>

## 第10問　出発点となる集合 A₀

二方向の単射 `f : α → β` と `g : β → α` から全単射を作ります。g を逆向きにたどれないのは、α のどの点でしょうか。

その点を集めて A₀ とし、f で進み g で戻るたびに A₁、A₂、… を作ります。全段階の和集合 `A*` を「星印の集合」と呼びます。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStage f g 0 ↔ a ∉ Set.range g := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第 0 段階 A₀ は g の像の補集合です。したがって a が A₀ に入ることは、`g b = a` を満たす b が一つもないことと同値です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStage f g 0 ↔ a ∉ Set.range g := by
  rfl
```

</details>

## 第11問　次の段階の定義

第10問の出発点から一往復すると、どの型に戻りますか。第 n 段階全体を動かしたときの行き先を、合成と像の記号で読みましょう。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (n : ℕ) : TextII.sbStage f g (n + 1) = (g ∘ f) '' TextII.sbStage f g n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第 n 段階の各点を f で送り、さらに g で戻します。こうして得られるすべての点を次の段階と定めるので、Aₙ₊₁ は `g ∘ f` による Aₙ の像です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (n : ℕ) : TextII.sbStage f g (n + 1) = (g ∘ f) '' TextII.sbStage f g n := by
  rfl
```

</details>

## 第12問　すべての段階の和集合

ある点が `A*` に入ることを示すには、すべての段階を調べる必要がありますか。第8回で学んだ添字付き和集合の所属条件を使いましょう。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStar f g ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`A*` はすべての Aₙ の和集合です。したがって a が `A*` に入ることと、a を含む段階が少なくとも一つ存在することは同値です。複数の段階に現れる可能性を排除する必要はありません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) : a ∈ TextII.sbStar f g ↔ ∃ n : ℕ, a ∈ TextII.sbStage f g n := by
  exact Set.mem_iUnion
```

</details>

## 第13問　A* は合成写像について閉じている

第12問で a を含む段階が一つ分かりました。そこから一往復した点は、どの段階に現れますか。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : g (f a) ∈ TextII.sbStar f g := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`a ∈ Aₙ` なら、一往復した `g (f a)` は Aₙ₊₁ に入ります。したがって `A*` の元から出発する限り、何度往復しても外には出ません。この閉性を第19問で使います。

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

`A*` の外に残った点を g で逆にたどれるでしょうか。もし原像がなければ、第10問のどの集合に入るか考えましょう。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : ∃ b : β, g b = a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
原像がなければ a は A₀ に入り、和集合 `A*` にも入ります。外側という仮定に矛盾するため、原像が存在します。ここでは `by_contra` による背理法で排中律を使いました。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : ∃ b : β, g b = a := by
  by_contra hr
  apply ha
  apply (TextII.sbStarMem f g a).mpr
  refine ⟨0, ?_⟩
  exact hr
```

</details>

## 第15問　条件分岐：A* の中での値

第14問で外側でも行き先を用意できると分かりました。そこで写像 `TextII.sbMap f g` を定めます。内側では f で進み、外側では g を逆にたどります。

`if ha : P then … else …` では、真の枝で `ha : P`、偽の枝で `ha : ¬ P` を使えます。内側にいると分かっているとき、どちらの枝が残りますか。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : TextII.sbMap f g a = f a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
写像の定義は、任意の点について `A*` に属するかどうかを排中律で分けます。ここでは所属の証明があるので、`dite_eq_left` に渡すと値が `f a` に定まります。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : TextII.sbMap f g a = f a := by
  unfold TextII.sbMap
  rw [dite_eq_left ha]
```

</details>

## 第16問　条件分岐：A* の外での値

第15問の外側の枝では、第14問で存在を示した原像を `Classical.choose` で一つ選びます。その選んだ値が正しいことを、どんな等式で確かめられますか。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : g (TextII.sbMap f g a) = a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`dite_eq_right` で外側の枝を取り出します。原像を選ぶところでは選択公理を使い、`Classical.choose_spec` でその原像を g で送ると a に戻ることを確認します。この段階では原像が一つだけとは仮定していません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : g (TextII.sbMap f g a) = a := by
  unfold TextII.sbMap
  rw [dite_eq_right ha]
  exact Classical.choose_spec (TextII.sbOutsideRange f g a ha)
```

</details>

## 第17問　単射性：両方とも内側

第15・16問の二つの計算規則を使って、出力の重複が起きないことを確かめます。両方の入力が内側なら、どの写像の単射性を使えますか。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∈ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
内側の a と b は、それぞれ `f a` と `f b` に写ります。二つの出力が等しければ f の単射性によって `a = b` です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∈ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  rw [TextII.sbInside f g a ha, TextII.sbInside f g b hb] at heq
  exact hf heq
```

</details>

## 第18問　単射性：両方とも外側

第17問と違い、二つの入力がどちらも外側です。選ばれた原像を具体的に知らなくても、等しい出力から入力を取り戻せますか。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∉ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
出力の等号の両辺に g を作用させると、第16問によってそれぞれ元の入力に戻ります。等しいものに同じ写像を作用させただけなので、g の単射性は使いません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∉ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  have h := congrArg g heq
  rw [TextII.sbOutside f g a ha, TextII.sbOutside f g b hb] at h
  exact h
```

</details>

## 第19問　単射性の核心：内側と外側の値は重ならない

内側の a と外側の b が同じ出力を持つと仮定します。両辺に g を作用させると、第13問の閉性に反するのはどちらの点ですか。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) : TextII.sbMap f g a ≠ TextII.sbMap f g b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
内側の値は `f a` です。外側の値を g で送ると b に戻るので、出力が一致すれば `g (f a) = b` です。左辺は閉性により `A*` に入りますが、右辺は外側です。したがって出力は一致しません。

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

第17〜19問で三つの場合を扱いました。二つの入力についてそれぞれ内外を分けると四通りです。第19問を向きを変えて使うのはどの場合でしょうか。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) : Function.Injective (TextII.sbMap f g) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
排中律を使い、`by_cases` で a と b がそれぞれ `A*` に入るかどうかを分けます。両方が内側なら f の単射性、両方が外側なら g による復元で `a = b` です。一方だけが内側なら、第19問により出力の一致が矛盾します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) : Function.Injective (TextII.sbMap f g) := by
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

## 第21問　全射性：後続段階から一つ戻る

今度は全射性です。出力 b を固定し、`g b` が第 n + 1 段階にあるとします。第11問の像の定義を一段戻すと、g の単射性を使える等式が見つかりますか。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (n : ℕ) (hn : g b ∈ TextII.sbStage f g (n + 1)) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`g b` が Aₙ₊₁ に入るので、Aₙ に `g (f a) = g b` を満たす a があります。g が単射なら `f a = b` です。a は Aₙ に入るので、`A*` の元でもあります。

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

## 第22問　全射性：g(b) が内側なら一つ戻れる

第21問ではどの段階にいるかが分かっていました。`g b` が和集合に入ることしか分からないとき、段階の番号が 0 になる可能性はありますか。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`g b` は b を原像に持つので、g の像の補集合 A₀ には入りません。所属する段階の番号は必ず後続の形になり、第21問で一つ前に戻れます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  rcases (TextII.sbStarMem f g (g b)).mp hb with ⟨n, hn⟩
  cases n
  exact False.elim (hn ⟨b, rfl⟩)
  exact TextII.sbStepBackSucc f g hg b _ hn
```

</details>

## 第23問　全射性：g(b) が内側の場合

第22問で見つけた f の原像を、構成中の写像の原像にも使えますか。その元がどこに属していたかが鍵です。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`g b` が内側なら、内側の元 a で `f a = b` となるものが存在します。第15問によってこの a での値は `f a` ですから、確かに b に届きます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  rcases TextII.sbStepBack f g hg b hb with ⟨a, ha, heq⟩
  refine ⟨a, ?_⟩
  rw [TextII.sbInside f g a ha]
  exact heq
```

</details>

## 第24問　全射性：g(b) が外側の場合

第23問とは逆に、`g b` が外側だとします。第16問の復元式を使うには、どの点を入力にすれば b に届くでしょうか。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∉ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
入力に `g b` を選びます。第16問により、この入力での出力を g で送ると `g b` に戻ります。g は単射なので、出力そのものが b です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∉ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  refine ⟨g b, ?_⟩
  apply hg
  exact TextII.sbOutside f g (g b) hb
```

</details>

## 第25問　構成した写像は全射

第23・24問を使って、どんな b にも原像があることを示しましょう。場合分けに使うのは、終域の元 b でしょうか、それとも定義域に移した点でしょうか。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) : Function.Surjective (TextII.sbMap f g) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
b を任意に取り、`by_cases` で `g b` が `A*` に入るかを排中律によって分けます。内側なら一段戻って f の原像を使い、外側なら `g b` 自身を入力に選びます。いずれの場合も b に届くので全射です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) : Function.Surjective (TextII.sbMap f g) := by
  intro b
  by_cases hb : g b ∈ TextII.sbStar f g
  exact TextII.sbSurjInside f g hg b hb
  exact TextII.sbSurjOutside f g hg b hb
```

</details>

## 第26問　Schröder–Bernstein の定理

第20問の単射性と第25問の全射性は、同じ写像について得られています。二方向の単射から、どの写像を選べば一つの全単射が得られますか。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (hg : Function.Injective g) : ∃ h : α → β, Function.Bijective h := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`A*` の内側で f を使い、外側では g の原像を一つ選ぶ写像を取ります。第20問により f の単射性からこの写像の単射性が、第25問により g の単射性から全射性が従います。したがって求める全単射が存在します。

この Lean の構成では排中律と古典的選択を使いました。g が単射なら外側の原像は一意です。数学ではその対応を順序対の集合として定義できるため、定理自体は選択公理を仮定せずに証明できます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (hg : Function.Injective g) : ∃ h : α → β, Function.Bijective h := by
  refine ⟨TextII.sbMap f g, ?_, ?_⟩
  exact TextII.sbInjective f g hf
  exact TextII.sbSurjective f g hg
```

</details>

### 紙で考える課題

次の三つの場合で、A₀、A₁、`A*` を求めてください。構成した写像は各入力をどこへ送りますか。

1. A と B がともに {0, 1, 2} で、f と g はともに恒等写像です。
2. A と B がともに ℕ で、f(n) = n + 2、g(n) = n です。
3. A と B がともに ℕ で、f(n) = n + 1、g(n) = n + 2 です。今度は内側と外側の両方を調べましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

**1. 両方が恒等写像の場合**

g の像は {0, 1, 2} 全体です。したがって `A₀ = ∅` です。空集合の像は空集合なので、`A₁ = ∅` となり、以後もすべて空です。よって `A* = ∅` です。どの入力も外側にあり、g の逆を使います。g は恒等写像なので、できた写像も各点を自分自身に送ります。

**2. 二つ先に送る f と恒等写像 g の場合**

今度も g の像は全体なので、`A₀ = A₁ = A* = ∅` です。合成は各数を 2 だけ増やしますが、出発点がないため次の段階にも点は現れません。外側で g の逆を使い、**すべての n について h(n) = n** となります。

| 入力 n | 0 | 1 | 2 | 3 |
| --- | --- | --- | --- | --- |
| f(n) | 2 | 3 | 4 | 5 |
| h(n) | 0 | 1 | 2 | 3 |

f の像には 0 と 1 がありません。それでも h はこの二つに届きます。最初に調べるのは、逆向きに使いたい **g の像** です。

**3. 両方の枝を使う場合**

g の像に 0 と 1 だけがありません。したがって `A₀ = {0, 1}` です。往復すると `g(f(n)) = n + 3` なので `A₁ = {3, 4}`、`A₂ = {6, 7}` と続きます。各段階で二つの元に 3 を加えるため、帰納法で `Aₖ = {3k, 3k + 1}` です。和集合 `A*` は 3 で割った余りが 0 または 1 の数全体です。

| 入力 | 所属 | 使う枝 | 出力 |
| --- | --- | --- | --- |
| 3k | 内側 | f で 1 増やす | 3k + 1 |
| 3k + 1 | 内側 | f で 1 増やす | 3k + 2 |
| 3k + 2 | 外側 | g の原像に戻る | 3k |

外側の点から 2 を引いてよいのは `g(3k) = 3k + 2` だからです。こうして **0 → 1 → 2 → 0**、**3 → 4 → 5 → 3**、… と、連続する三つずつの数が巡回します。各組の中で全員が一度ずつ出力になるので、番号の重複も漏れもありません。

</details>

## 第27問　後続写像の例：最初の段階

第26問で作った写像を自然数で追ってみましょう。f と g を両方とも後続写像 `Nat.succ` にします。第17回第45問で見つけた、出力に現れない数が出発点です。ほかにも出発点はあるでしょうか。

```lean
example : TextII.sbStage Nat.succ Nat.succ 0 = ({0} : Set ℕ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自然数の 0 は後続写像の像に入りません。正の自然数 a には直前の数があるので、ほかに漏れる数はありません。よって `A₀ = {0}` です。ここでの背理法では、自然数の 0 との等号を判定できます。

### Lean での証明

```lean
example : TextII.sbStage Nat.succ Nat.succ 0 = ({0} : Set ℕ) := by
  ext a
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

第27問の出発点から一往復するとどうなりますか。ある段階が一点集合だと仮定し、次の段階に入る元を両方向の包含で確かめましょう。

```lean
example (n : ℕ) (ih : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ)) : TextII.sbStage Nat.succ Nat.succ (n + 1) = ({2 * (n + 1)} : Set ℕ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
後続写像を二度使うと数は 2 増えます。Aₙ の唯一の元 `2 * n` は `2 * (n + 1)` に写ります。これが次の段階のすべての元を尽くし、実際にその点へ届くことも確認できました。

### Lean での証明

```lean
example (n : ℕ) (ih : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ)) : TextII.sbStage Nat.succ Nat.succ (n + 1) = ({2 * (n + 1)} : Set ℕ) := by
  ext a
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

第27問の出発点と第28問の一往復の計算を、任意の段階につなげましょう。第17回第16問のように `revert n` で番号をゴールに戻すと帰納法を使えます。

```lean
example (n : ℕ) : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
A₀ は 0 だけからなります。Aₙ が 2n だけを含む一点集合なら、後続写像を二度使った Aₙ₊₁ も 2(n + 1) だけを含む一点集合です。したがって帰納法により、どの n でも `Aₙ = {2n}` です。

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

第29問で各段階が分かりました。段階の番号を自由に動かしてすべて合わせると、どんな自然数が現れますか。

```lean
example (a : ℕ) : a ∈ TextII.sbStar Nat.succ Nat.succ ↔ ∃ n : ℕ, a = 2 * n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
和集合に入る数は、どれかの段階の唯一の元 2n なので偶数です。逆に 2n と書ける数は Aₙ に現れます。これで `A*` は偶数全体だと分かります。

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

第30問を奇数に適用すると、どんな等式が必要になりますか。後続写像の例で、外側の計算規則を使う準備をします。

```lean
example (n : ℕ) : 2 * n + 1 ∉ TextII.sbStar Nat.succ Nat.succ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
奇数が `A*` に入れば `2 * n + 1 = 2 * k` となる自然数 k があるはずです。左辺と右辺は 2 で割った余りが異なるので、そのような k は存在しません。

### Lean での証明

```lean
example (n : ℕ) : 2 * n + 1 ∉ TextII.sbStar Nat.succ Nat.succ := by
  intro h
  rcases (TextII.succStarEven (2 * n + 1)).mp h with ⟨k, hk⟩
  omega
```

</details>

## 第32問　後続写像の例：偶数と奇数での値

第30・31問を使い、偶数とそのすぐ次の奇数で構成した写像の値を調べましょう。それぞれ第15・16問のどちらの計算規則を使えますか。

```lean
example (n : ℕ) : TextII.sbMap Nat.succ Nat.succ (2 * n) = 2 * n + 1 ∧ TextII.sbMap Nat.succ Nat.succ (2 * n + 1) = 2 * n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
偶数 2n は内側なので後続の 2n + 1 に進みます。奇数 2n + 1 は外側なので、後続を取るとその奇数になる 2n に戻ります。できた全単射は 0 と 1、2 と 3、… を交換します。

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

右端の 1 を加えると `[0, 1)` の濃度は大きくなるでしょうか。まず各点を同じ実数のまま `[0, 1]` に移し、異なる点が区別できるか調べます。

```lean
example : Function.Injective TextII.halfToClosed := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
包含写像は値を変えません。閉区間で出力が等しければ、実数としての値が等しく、半開区間での入力も一致します。`have` で出力側の値の等式を先に取り出すと、Lean は `Subtype.val` の入力を閉区間の型に決められます。

### Lean での証明

```lean
example : Function.Injective TextII.halfToClosed := by
  intro a b hab
  have heq := congrArg Subtype.val hab
  apply Subtype.ext
  exact heq
```

**画面の二種類の矢印**　`a : ↑TextII.HalfInterval` は、半開区間の点を一つの型の元として扱っています。一方、`↑a = ↑b` は、二つの点の実数としての値 `a.val` と `b.val` が等しいという意味です。

**どうして先に `have` を使うのでしょうか。** `hab` は閉区間での等式で、ゴールは半開区間での等式です。先に `apply Subtype.ext` とすると、ゴールに合わせて `Subtype.val` が半開区間の元を受け取ると解釈され、`exact congrArg Subtype.val hab` が型の不一致で止まります。`have heq := …` なら、`hab` だけから閉区間の元の値を比べると分かります。最後に `exact heq` が通るのは、包含で実数の値が変わらないからです。

</details>

## 第34問　縮小写像の値が半開区間に属する

第33問と逆向きに、右端の 1 も含めて全点を半開区間へ収めたいとします。各点を半分にすると、右端でも厳密な不等式が成り立ちますか。

```lean
example (x : TextII.ClosedInterval) : 0 ≤ x.val / 2 ∧ x.val / 2 < 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`0 ≤ x ≤ 1` なら `0 ≤ x / 2 ≤ 1 / 2` です。右端の像も 1 より小さいため、どの点の像も半開区間に入ります。

### Lean での証明

```lean
example (x : TextII.ClosedInterval) : 0 ≤ x.val / 2 ∧ x.val / 2 < 1 := by
  constructor
  linarith [x.property.1]
  linarith [x.property.2]
```

</details>

## 第35問　閉区間から半開区間への単射

第34問で作れると分かった写像で、二つの点が重なることはありますか。半分にした後の等式を元の値の比較に戻しましょう。

```lean
example : Function.Injective TextII.closedToHalf := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
出力が等しければ `a / 2 = b / 2` です。両辺を 2 倍して実数としての値が一致するので、閉区間の元としても一致します。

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

第33問と第35問の写像は互いに逆でしょうか。逆写像の組になっていなくても、第26問の定理を使うための仮定はそろっていますか。

```lean
example : TextII.SameSize TextII.HalfInterval TextII.ClosedInterval := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
包含と半分にする写像は、どちらも単射です。Schröder–Bernstein の定理で全単射が得られ、`Equiv.ofBijective` で古典的選択を使って逆写像を備えた対応にします。右端を一つ加えても濃度は変わりません。

### Lean での証明

```lean
example : TextII.SameSize TextII.HalfInterval TextII.ClosedInterval := by
  rcases TextII.schroederBernstein _ _ TextII.halfToClosedInj TextII.closedToHalfInj with ⟨h, hh⟩
  exact ⟨Equiv.ofBijective h hh⟩
```

</details>

### 紙で考える課題

A = [0, 1)、B = [0, 1] とし、f は包含、g(x) = x/2 とします。A₀、A₁ から Aₙ の式を予想し、`A*` の外に残る点をすべて挙げてください。第26問の写像を場合分けして書くと、1/2 と 0 はそれぞれどこに写りますか。端点 1 にはどうすれば届きますか。

<details>
<summary>紙の課題の解答例を開く</summary>

**段階を求めます。** g は閉区間 [0, 1] を [0, 1/2] に写します。出発点はその像から漏れる点なので、`A₀ = (1/2, 1)` です。1/2 は g(1) として届き、1 はもともと A に入っていません。

一往復で値が半分になり、`A₁ = (1/4, 1/2)`、`A₂ = (1/8, 1/4)` と続きます。両端を半分にしても開区間のままなので、帰納法で次の式が得られます。

$$
A_n=\left(\frac{1}{2^{n+1}},\frac{1}{2^n}\right)\quad(n=0,1,2,\ldots).
$$

**区間の境目を調べます。** 0 と各境界点はどの開区間にも入りません。逆に、`0 < x < 1` とすると、数列 $2^{-k}$ は 0 に近づくので、$2^{-k}\le x$ となる最小の正の整数 k を取れます。最小性から $x<2^{-(k-1)}$ です。左の等号が成り立てば境界点で、厳密な不等号なら $x\in A_{k-1}$ です。したがって、`A*` の外はちょうど 0 と $2^{-k}$（$k\ge1$）の全体です。

![開区間の内部は動かさず、1/8 を 1/4 に、1/4 を 1/2 に、1/2 を 1 に移す写像。0 は固定します。](world18-interval.svg)

**全単射を書きます。** 内側では包含 f を使い、外側では g の逆を使います。

$$
h(x)=\begin{cases}
x & (x\in A^*),\\
2x & (x=0\ \text{or}\ x=2^{-k},\ k\ge1).
\end{cases}
$$

| 入力 x | 0 | 1/8 | 1/4 | 3/8 | 1/2 | 3/4 |
| --- | --- | --- | --- | --- | --- | --- |
| 出力 h(x) | 0 | 1/4 | 1/2 | 3/8 | 1 | 3/4 |

特に **h(1/2) = 1、h(0) = 0** です。正の境界点だけが一つ右の境界点に移り、1 も新たに埋まります。もとの 1/2 には 1/4 が、1/4 には 1/8 が来ます。どの境界点にも一つだけ原像があり、内部の点とも重なりません。

</details>

## 第37問　濃度の比較：反射性

第36問では、別々の型を二方向の単射で比べました。ここからは `TextII.SizeLE` の性質を調べます。任意の型を自分自身と比べるには、どんな写像が使えますか。

```lean
example (α : Type*) : TextII.SizeLE α α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
恒等写像の出力が等しいとき、それはそのまま入力の等式です。したがってどの型にも自分自身への単射があり、濃度の比較は反射的です。

### Lean での証明

```lean
example (α : Type*) : TextII.SizeLE α α := by
  apply TextII.sizeLEOfInj (id : α → α)
  intro a b h
  exact h
```

</details>

## 第38問　濃度の比較：推移性

第5問では全単射をつなぎました。今回は α から β、β から γ への単射だけが与えられます。合成で入力を区別できるでしょうか。

```lean
example {α β γ : Type*} (hab : TextII.SizeLE α β) (hbc : TextII.SizeLE β γ) : TextII.SizeLE α γ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
合成した出力が一致したら、後の写像の単射性で中間の値が一致し、最初の写像の単射性で入力が一致します。したがって α の濃度は γ の濃度以下です。

### Lean での証明

```lean
example {α β γ : Type*} (hab : TextII.SizeLE α β) (hbc : TextII.SizeLE β γ) : TextII.SizeLE α γ := by
  rcases hab with ⟨f⟩
  rcases hbc with ⟨g⟩
  apply TextII.sizeLEOfInj (g ∘ f)
  exact TextII.compInjective f g f.injective g.injective
```

</details>

## 第39問　二方向の単射から濃度の一致へ

第37・38問に続いて、大小が両向きに成り立つ場合を調べます。第36問の二つの区間を思い出すと、同じだと言えるのは何でしょうか。

```lean
example {α β : Type*} (hab : TextII.SizeLE α β) (hba : TextII.SizeLE β α) : TextII.SameSize α β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
各向きの埋め込みを取り出し、第26問の Schröder–Bernstein の定理を使うと全単射が存在します。`Equiv.ofBijective` で古典的選択を使って逆写像も与えます。得られたのは濃度の一致で、二つの型が同一だという結論までは出ません。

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

第39問の逆を考えます。逆写像付きの対応が一つあれば、向きの違う二つの単射をどう取り出せますか。

```lean
example {α β : Type*} (h : TextII.SameSize α β) : TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
全単射 e と逆写像 `e.symm` はどちらも単射です。それぞれの単射性から一方向ずつ濃度の大小が得られます。逆写像がすでに与えられているので、新たに原像を選ぶ必要はありません。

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

第39・40問を合わせると、「同じ濃度」を単射だけでどう言い換えられますか。どちらの向きが Schröder–Bernstein の定理を使うか確かめましょう。

```lean
example {α β : Type*} : TextII.SameSize α β ↔ TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
順方向は全単射とその逆写像を使います。逆方向は二つの単射から全単射を作る第39問です。以後は `TextII.sizeIffMutual` で二つの見方を行き来できます。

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

第7問で比較した有限型に戻ります。`m ≤ n` のとき、`Fin m` で使える番号を同じ値のまま `Fin n` に移しても、元の番号を区別できるでしょうか。

```lean
example {m n : ℕ} (h : m ≤ n) : Function.Injective (TextII.finInclude h) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
移した先の二つの番号が等しければ、`Fin.val` で取り出した自然数も等しくなります。移すときに値を変えていないので、`Fin.ext` によって元の二つの番号が等しいと分かります。

### Lean での証明

```lean
example {m n : ℕ} (h : m ≤ n) : Function.Injective (TextII.finInclude h) := by
  intro a b hab
  have heq := congrArg Fin.val hab
  apply Fin.ext
  exact heq
```

**画面の矢印を読みます。** `↑a = ↑b` の矢印は、`Fin m` の番号を自然数として読む印です。`heq` にある `↑(TextII.finInclude h a)` も同じ自然数 `a.val` になります。第33問と同じく、`have` の時点では `hab` から出力側の型 `Fin n` を決め、`apply Fin.ext` の後は入力側の型 `Fin m` で番号を比べます。

</details>

## 第43問　有限型：要素数の大小から濃度の大小

第42問の番号の包含を、番号の付いていない二つの有限型の間で使うにはどうしますか。α の番号付け、番号の包含、β の番号付けの逆という三つの写像を合成します。

```lean
example {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) : TextII.SizeLE α β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
α の元から番号へ移り、番号の範囲を広げ、β の元へ戻します。どの段階も単射なので合成は単射です。合成の記号 `∘` は右から順に読みます。二つの番号付けは `Fintype.equivFin` が古典的選択で与えます。

### Lean での証明

```lean
example {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α ≤ Fintype.card β) : TextII.SizeLE α β := by
  apply TextII.sizeLEOfInj ((Fintype.equivFin β).symm ∘ TextII.finInclude h ∘ Fintype.equivFin α)
  intro a b hab
  apply (Fintype.equivFin α).injective
  apply TextII.finIncludeInj h
  apply (Fintype.equivFin β).symm.injective
  exact hab
```

</details>

## 第44問　有限型：濃度の大小と要素数の大小

第43問で、要素数の大小から単射を作れました。逆に、単射があるのに出発側の元の方が多いということは起こりますか。

```lean
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLE α β ↔ Fintype.card α ≤ Fintype.card β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
出力の重複しない写像があれば、入力の個数は出力を置ける場所の個数以下です。逆向きは第43問です。したがって有限型では単射による比較と要素数の比較が一致します。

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

第44問の「以下」を「より小さい」に変えるには、どの場合を除外すればよいでしょうか。第7問の等号の判定も使います。

```lean
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLT α β ↔ Fintype.card α < Fintype.card β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`TextII.SizeLT α β` は、α の濃度が β 以下で、しかも等しくないという条件です。有限型についてはこの二つを要素数の比較に直せます。自然数では `m ≤ n` かつ `m ≠ n` は `m < n` と同値です。

### Lean での証明

```lean
example {α β : Type*} [Fintype α] [Fintype β] : TextII.SizeLT α β ↔ Fintype.card α < Fintype.card β := by
  unfold TextII.SizeLT
  rw [TextII.sizeLEIffCardLE, TextII.sameSizeIffCardEq]
  omega
```

</details>

## 第46問　正の自然数から整数への単射

第17回で扱った正の自然数と、負の数や 0 も含む整数を比べます。正の自然数をそのまま整数に移すと、異なる入力が同じ値になることはありますか。

```lean
example : Function.Injective TextII.posToInt := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
正の自然数 a と b の整数としての値が等しければ、もとの自然数としての値も等しくなります。部分型の元は値の一致で決まるので、a と b は等しく、この写像は単射です。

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

第46問の逆向きには、負の整数と 0 にも正の番号を付ける必要があります。`TextII.intCode z` は非負なら `2 * z + 1`、負なら `-2 * z` です。どちらの式でも番号は正ですか。

```lean
example (z : ℤ) : 0 < TextII.intCode z := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
z が非負なら 2z + 1 は 1 以上です。負なら −2z は正です。特に 0 にも正の番号が付きます。ここでの `by_cases` は整数の大小を判定できることを使います。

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

第47問の二つの式から同じ番号が生じる可能性はありますか。入力がどちらの枝に入ったか、出力を 2 で割った余りから読み取ってみましょう。

```lean
example : Function.Injective TextII.intCode := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
非負の整数には奇数、負の整数には偶数が付きます。番号が一致した二つの整数は同じ枝に入り、`2 * a + 1 = 2 * b + 1` または `-2 * a = -2 * b` から `a = b` が従います。第47問と同様、整数の符号は判定できます。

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

第48問までは番号も整数型でした。`Int.toNat` は負の整数を 0 にするので、自然数に変換してから整数へ戻したときに元の番号が残る理由を確かめましょう。

```lean
example (z : ℤ) : ((TextII.intCode z).toNat : ℤ) = TextII.intCode z := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第47問より符号化した値は正なので非負です。非負の整数には `Int.toNat` による切り捨てが起きず、整数に戻すと変換前の値に一致します。

### Lean での証明

```lean
example (z : ℤ) : ((TextII.intCode z).toNat : ℤ) = TextII.intCode z := by
  exact Int.toNat_of_nonneg (le_of_lt (TextII.intCodePos z))
```

</details>

## 第50問　自然数に変換しても正

第49問の変換では値が保存されました。正の自然数の型 `TextII.PosNat` に必要な、自然数としての正値性をどう引き出しますか。

```lean
example (z : ℤ) : 0 < (TextII.intCode z).toNat := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
変換した自然数が 0 なら、整数に戻した値も 0 です。第49問によればこれは元の符号化の値であり、第47問の正値性に反します。したがって変換後の自然数も正です。

### Lean での証明

```lean
example (z : ℤ) : 0 < (TextII.intCode z).toNat := by
  have hp := TextII.intCodePos z
  have hc := TextII.intCodeCast z
  omega
```

</details>

## 第51問　正の自然数の値を整数で読む

第50問の証明を値に添えた写像が `TextII.intToPos` です。正の自然数から値を取り出して整数として見ると、第49問のどの式になりますか。

```lean
example (z : ℤ) : ((TextII.intToPos z).val : ℤ) = TextII.intCode z := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
部分型の値を取り出すと、符号化した整数を自然数に変換したものが残ります。それを整数へ戻すと第49問により元の符号化の値に一致します。画面の `↑↑` は、自然数の値を取り出してから整数に移す二段階を表します。

### Lean での証明

```lean
example (z : ℤ) : ((TextII.intToPos z).val : ℤ) = TextII.intCode z := by
  exact TextII.intCodeCast z
```

</details>

## 第52問　整数から正の自然数への単射

第51問の等式を二つの入力に使いましょう。正の自然数としての出力が一致したとき、第48問の単射性をどのように使えますか。

```lean
example : Function.Injective TextII.intToPos := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
二つの出力に第46問の写像を作用させると、整数としても同じ値です。第51問によって二つの整数の符号化が一致します。第48問から元の整数も等しいので、正の自然数への写像は単射です。

### Lean での証明

```lean
example : Function.Injective TextII.intToPos := by
  intro a b hab
  have h := congrArg TextII.posToInt hab
  unfold TextII.posToInt at h
  rw [TextII.intToPosCast a, TextII.intToPosCast b] at h
  exact TextII.intCodeInj h
```

</details>

## 第53問　正の自然数と整数の濃度は等しい

第46問と第52問で用意した二つの単射を使います。互いに逆だと確かめなくても、正の自然数と整数が同じ濃度だと言えるのはなぜでしょうか。

```lean
example : TextII.SameSize TextII.PosNat ℤ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
正の自然数から整数への包含は単射です。逆方向には整数を正の奇数と偶数に振り分ける単射があります。第39問を使うと、Schröder–Bernstein の定理により両者の濃度が等しいと分かります。

### Lean での証明

```lean
example : TextII.SameSize TextII.PosNat ℤ := by
  apply TextII.sizeLEAntisymm
  exact TextII.sizeLEOfInj TextII.posToInt TextII.posToIntInj
  exact TextII.sizeLEOfInj TextII.intToPos TextII.intToPosInj
```

### 第18回のまとめ

#### 二方向の単射から全単射を作る
`f : α → β` と `g : β → α` が単射だとします。g の像から漏れた点を A₀ に集め、一往復するたびに次の段階を作ります。その和集合 `A*` の内側では f で進み、外側では g の原像に戻るのが `TextII.sbMap f g` です。

#### 内側と外側で値が重ならない理由
内側から一往復しても `A*` の中にいます。内側と外側で出力が一致すれば、g で戻した点が内側と外側に同時に属し、閉性に反します。全射性の証明では、出力 b に対して `g b` が内側なら一段戻り、外側ならその点を入力にできます。

#### 後続写像と区間
両方に後続写像を使うと、`A*` は偶数全体になり、全単射は 0 と 1、2 と 3、… を交換します。冒頭の区間では包含と半分にする写像が単射なので、右端を加えても濃度は同じです。紙の課題では、右端を空けるためにどの点を動かすかも調べました。

#### 有限型と無限集合の比較
有限型では、濃度の一致・大小・狭義の大小は、要素数の `=`・`≤`・`<` とそれぞれ一致します。正の自然数と整数の比較では、包含と整数の符号化を使い、両方向に単射を作って同じ濃度だと示しました。

#### 排中律と古典的選択
第14問の `by_contra` と第20・25問の `by_cases` で排中律を使います。`TextII.sbMap` も `A*` への所属を古典論理で判定し、外側では `Classical.choose` で原像を選びます。第16問でその性質を確かめました。第2・36・39問の `Equiv.ofBijective` や第6・43問の `Fintype.equivFin` も古典的選択を使います。これは Lean での今回の構成が依存する公理です。Schröder–Bernstein の定理は、古典的な集合論では選択公理を仮定せずに証明できます。

次に学べるのは第19回「可算集合」と第21回「Cantor の定理」です。

</details>

### 紙で考える課題

Schröder–Bernstein の定理を使わずに、1、2、3、4、5、… を順に 0、1、−1、2、−2、… に送る全単射を式で書いてください。逆写像を作り、二つの合成を調べましょう。第53問と比べ、どんな違いがありますか。

<details>
<summary>紙の課題の解答例を開く</summary>

**正の番号を整数に変えます。** 正の奇数は `2k + 1`（k ≥ 0）、正の偶数は `2k`（k ≥ 1）と書けます。そこで次のように定めます。

| 正の番号 n | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 整数 h(n) | 0 | 1 | −1 | 2 | −2 | 3 | −3 |

$$
h(2k+1)=-k\quad(k\ge0),\qquad h(2k)=k\quad(k\ge1).
$$

**逆向きの番号付け** は、正の整数には偶数、0 以下の整数には奇数を使います。

$$
r(z)=\begin{cases}2z & (z>0),\\1-2z & (z\le0).\end{cases}
$$

- k ≥ 1 なら `r(h(2k)) = r(k) = 2k`、k ≥ 0 なら `r(h(2k + 1)) = r(−k) = 2k + 1` です。
- z > 0 なら `h(r(z)) = h(2z) = z`、z ≤ 0 なら `h(r(z)) = h(2(−z) + 1) = z` です。

したがって両方向に元へ戻れます。第53問では、逆向きの二つの単射を用意すれば十分でした。ここでは対応を指定したので、その指定に合う逆写像まで求めました。第47問の `TextII.intCode` と比較すると、今回の番号は `r(z) = TextII.intCode (-z)` です。例えば 1 と −1 の番号が入れ替わります。

</details>
