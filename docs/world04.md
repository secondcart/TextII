# 第4ワールド：量化記号

Math215 第II巻 第4章（本文141〜144ページ）に対応。講座第17回を基に構成。

## 読み方

制限付き全称量化は所属を仮定する含意、制限付き存在量化は所属を証明する連言です。量化を否定するときは範囲・順序を保ちます。

正の自然数は `TextII.PosNat`、値は `.val`、正性の証明は `.property` です。Lean の `ℕ` は0を含みます。

## 1. 任意の実数の平方は非負

全称命題は特定の数を選ぶのではなく、任意の実数について証明します。

```lean
example : ∀ x : ℝ, 0 ≤ x ^ 2 := by
  intro x
  exact sq_nonneg x
```

1. `intro x` — `intro x` で任意の実数を固定します。
2. `exact sq_nonneg x` — 平方の非負性を表す `exact sq_nonneg x` を使います。

x に特別な条件を課さず証明したため、すべての実数について成り立ちます。

## 2. 全称命題を特定の元に適用する

`∀ x ∈ A, P x` は `∀ x : α, x ∈ A → P x` の略記です。Set α は α の元からなる集合、∈ は所属を表します。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) (h : ∀ x ∈ A, P x) (a : α) (ha : a ∈ A) : P a := by
  apply h
  exact ha
```

1. `apply h` — `h` を使ってゴールを所属条件に戻します。`apply h`。
2. `exact ha` — 所属条件は `ha` です。`exact ha`。

`exact h a ha` と一行で書くこともできます。全称命題は適用する対象と所属の証明を受け取ります。

## 3. 平方が9になる実数を選ぶ

存在量化では任意の対象を取るのではなく、条件を満たす候補を自分で選びます。

```lean
example : ∃ x : ℝ, x ^ 2 = 9 := by
  refine ⟨3, ?_⟩
  norm_num
```

1. `refine ⟨3, ?_⟩` — 3 を選び、条件をゴールとして残す `refine ⟨3, ?_⟩` を使います。
2. `norm_num` — 3 の平方が9であることを `norm_num` で確かめます。

`use` でも証人を選べますが、自動でゴールが閉じる場合があります。ここでは refine で証人の選択と検証を明確に分けました。

## 4. 存在命題から条件の一部を取り出す

制限付き存在量化は所属条件と性質の連言です。仮定から証人と条件を取り出し、同じ証人を結論に使います。

```lean
example {α : Type*} (A : Set α) (P Q : α → Prop) (h : ∃ x ∈ A, P x ∧ Q x) : ∃ x ∈ A, P x := by
  rcases h with ⟨x, hxA, hp, hq⟩
  refine ⟨x, ?_⟩
  exact ⟨hxA, hp⟩
```

1. `rcases h with ⟨x, hxA, hp, hq⟩` — `rcases h with ⟨x, hxA, hp, hq⟩` で証人と3条件を取り出します。
2. `refine ⟨x, ?_⟩` — 同じ証人を選びます。`refine ⟨x, ?_⟩`。
3. `exact ⟨hxA, hp⟩` — 所属と P の両方を `exact ⟨hxA, hp⟩` で渡します。

Q の証明は結論では要求されません。必要な情報だけを再利用できます。

## 5. 一意存在：2倍すると6になる実数

∃! は条件を満たす対象がただ一つ存在するという意味です。候補3の存在性と、任意の解が3に等しいという一意性を示します。

```lean
example : ∃! x : ℝ, 2 * x = 6 := by
  refine ⟨3, ?_, ?_⟩
  norm_num
  intro y hy
  linarith
```

1. `refine ⟨3, ?_, ?_⟩` — `refine ⟨3, ?_, ?_⟩` で候補3と、存在性・一意性の2つのゴールを用意します。
2. `norm_num` — まず 2*3=6 を `norm_num` で確認します。
3. `intro y hy` — 一意性のゴールです。`intro y hy` で任意の解 y とその条件を導入します。
4. `linarith` — 2*y=6 から y=3 が従います。`linarith`。

一つの解を見つけるだけでは一意存在の証明になりません。すべての解がその候補に一致することも必要です。

## 6. 制限付き全称量化：正の実数

集合 {x : ℝ | 0 < x} は正の実数全体です。全称量化では集合への所属を仮定し、そのとき条件が成り立つことを示します。

```lean
example : ∀ x ∈ ({x : ℝ | 0 < x}), 0 ≤ x := by
  intro x hx
  change 0 < x at hx
  exact le_of_lt hx
```

1. `intro x hx` — `intro x hx` で任意の実数 x と所属条件を導入します。
2. `change 0 < x at hx` — 所属条件の意味を明示します。`change 0 < x at hx`。
3. `exact le_of_lt hx` — 正なら非負です。`exact le_of_lt hx`。

全称量化で所属条件を仮定するのは、集合の外の対象について何も要求していないためです。

## 7. 制限付き存在量化：正で平方が4

今度は候補が集合に属することも証明する必要があります。-2も平方は4ですが正ではありません。

```lean
example : ∃ x ∈ ({x : ℝ | 0 < x}), x ^ 2 = 4 := by
  refine ⟨2, ?_, ?_⟩
  change 0 < (2 : ℝ)
  norm_num
  norm_num
```

1. `refine ⟨2, ?_, ?_⟩` — 正の解2を選び、所属条件と平方の条件を残します。`refine ⟨2, ?_, ?_⟩`。
2. `change 0 < (2 : ℝ)` — 所属条件を `change 0 < (2 : ℝ)` で不等式にします。
3. `norm_num` — 2が正であることを `norm_num` で証明します。
4. `norm_num` — 次のゴールは平方が4であることです。`norm_num`。

制限付き存在量化は所属と性質の両方が必要なので、含意でなく連言になります。

## 8. 任意の実数より大きい実数が存在する

∀ x の後に ∃ y があるため、選ぶ y は x に依存して構いません。

```lean
example : ∀ x : ℝ, ∃ y : ℝ, y > x := by
  intro x
  use x + 1
  linarith
```

1. `intro x` — `intro x` で任意の実数を導入します。
2. `use x + 1` — xより1大きい実数を選びます。`use x + 1`。
3. `linarith` — x+1>x を `linarith` で証明します。

証人 y は先に固定された x を使って選べます。

## 9. すべての実数より大きい実数は存在しない

前問と量化順序が逆です。一つの y がすべての x より大きいと仮定し、矛盾を導きます。

```lean
example : ¬ (∃ y : ℝ, ∀ x : ℝ, y > x) := by
  intro h
  rcases h with ⟨y, hy⟩
  have hbad : y > y + 1 := hy (y + 1)
  linarith
```

1. `intro h` — `intro h` でそのような y が存在すると仮定します。
2. `rcases h with ⟨y, hy⟩` — `rcases h with ⟨y, hy⟩` で y と全称命題を取り出します。
3. `have hbad : y > y + 1 := hy (y + 1)` — x に y+1 を代入します。`have hbad : y > y + 1 := hy (y + 1)`。
4. `linarith` — y>y+1 は矛盾です。`linarith`。

∃ y が先なら、y を x に応じて選び直せません。量化の順序を一般に交換することはできません。

## 10. 全称量化どうしの交換

対象の範囲が互いに依存しない場合、同じ種類の量化記号は交換できます。P の引数順は変えません。

```lean
example {α β : Type*} (P : α → β → Prop) : (∀ x : α, ∀ y : β, P x y) ↔ (∀ y : β, ∀ x : α, P x y) := by
  constructor
  intro h y x
  exact h x y
  intro h x y
  exact h y x
```

1. `constructor` — `constructor` で2方向に分けます。
2. `intro h y x` — 順方向です。`intro h y x` で仮定と新しい順序の変数を導入します。
3. `exact h x y` — 元の順序で仮定を適用します。`exact h x y`。
4. `intro h x y` — 逆方向です。`intro h x y`。
5. `exact h y x` — 仮定の順序に合わせて `exact h y x`。

量化の順番と P に引数を渡す順番を区別しましょう。

## 11. 存在量化どうしの交換

二つの証人が存在するとき、順番を変えて同じ証人を選ぶことができます。

```lean
example {α β : Type*} (P : α → β → Prop) : (∃ x : α, ∃ y : β, P x y) ↔ (∃ y : β, ∃ x : α, P x y) := by
  constructor
  intro h
  rcases h with ⟨x, y, hp⟩
  exact ⟨y, x, hp⟩
  intro h
  rcases h with ⟨y, x, hp⟩
  exact ⟨x, y, hp⟩
```

1. `constructor` — `constructor` で同値を2方向に分けます。
2. `intro h` — `intro h` で左辺を仮定します。
3. `rcases h with ⟨x, y, hp⟩` — `rcases h with ⟨x, y, hp⟩` で2つの証人を得ます。
4. `exact ⟨y, x, hp⟩` — `exact ⟨y, x, hp⟩` で順番を交換します。
5. `intro h` — 逆方向です。`intro h`。
6. `rcases h with ⟨y, x, hp⟩` — `rcases h with ⟨y, x, hp⟩`。
7. `exact ⟨x, y, hp⟩` — 元の順に戻します。`exact ⟨x, y, hp⟩`。

同じ種類の量化記号は、範囲が独立なら交換できます。

## 12. 全称量化の否定：反例が存在する

命題4.3の第一式です。左から右には古典論理の背理法を用い、反例がないと仮定して元の全称命題を導きます。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∀ x ∈ A, P x)) ↔ (∃ x ∈ A, ¬ P x) := by
  constructor
  intro h
  by_contra hnone
  apply h
  intro x hx
  by_contra hpx
  exact hnone ⟨x, hx, hpx⟩
  intro h hall
  rcases h with ⟨x, hx, hpx⟩
  exact hpx (hall x hx)
```

1. `constructor` — `constructor` で2方向に分けます。
2. `intro h` — `intro h` で全称命題の否定を仮定します。
3. `by_contra hnone` — 反例がないと仮定します。`by_contra hnone`。
4. `apply h` — 元の全称命題を証明すれば矛盾します。`apply h`。
5. `intro x hx` — `intro x hx` で A の任意の元を取ります。
6. `by_contra hpx` — `by_contra hpx` で P x が偽だと仮定します。
7. `exact hnone ⟨x, hx, hpx⟩` — x が反例です。`exact hnone ⟨x, hx, hpx⟩`。
8. `intro h hall` — 逆方向です。`intro h hall` で反例の存在と全称命題を仮定します。
9. `rcases h with ⟨x, hx, hpx⟩` — `rcases h with ⟨x, hx, hpx⟩` で反例を得ます。
10. `exact hpx (hall x hx)` — 全称命題を反例に適用して矛盾を得ます。`exact hpx (hall x hx)`。

全称量化の否定は範囲を保ったまま存在量化に変わります。順方向は一般に古典論理が必要ですが、逆方向は不要です。

## 13. 存在量化の否定：どの元も満たさない

命題4.3の第二式です。存在しないという仮定に、条件を満たす具体的な元を渡すと矛盾します。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∃ x ∈ A, P x)) ↔ (∀ x ∈ A, ¬ P x) := by
  constructor
  intro h x hx hp
  exact h ⟨x, hx, hp⟩
  intro h hex
  rcases hex with ⟨x, hx, hp⟩
  exact h x hx hp
```

1. `constructor` — `constructor` で両方向を証明します。
2. `intro h x hx hp` — 順方向です。`intro h x hx hp` で存在の否定と A の元 x、その性質を仮定します。
3. `exact h ⟨x, hx, hp⟩` — x が存在の証人になるので矛盾します。`exact h ⟨x, hx, hp⟩`。
4. `intro h hex` — 逆方向です。`intro h hex` で全称命題と存在命題を仮定します。
5. `rcases hex with ⟨x, hx, hp⟩` — `rcases hex with ⟨x, hx, hp⟩` で証人を取り出します。
6. `exact h x hx hp` — 全称命題を証人に適用します。`exact h x hx hp`。

この同値は両方向とも古典論理を使わず証明できます。

## 14. 空集合についての全称命題

空集合には元がありません。空集合に属するという仮定から矛盾が導けるため、条件 P の内容にかかわらず全称命題は真です。

```lean
example {α : Type*} (P : α → Prop) : ∀ x ∈ (∅ : Set α), P x := by
  intro x hx
  exfalso
  change False at hx
  exact hx
```

1. `intro x hx` — `intro x hx` で元と所属を仮定します。
2. `exfalso` — 前回学んだ `exfalso` でゴールを False にします。
3. `change False at hx` — 空集合への所属は定義上 False です。`change False at hx`。
4. `exact hx` — `exact hx` で矛盾を示します。

空集合の場合の全称命題は空虚に真です。P x 自体を無条件に証明したわけではありません。

## 15. 空集合についての存在命題

空集合に条件を満たす元があると仮定します。所属だけで矛盾が得られます。

```lean
example {α : Type*} (P : α → Prop) : ¬ (∃ x ∈ (∅ : Set α), P x) := by
  intro h
  rcases h with ⟨x, hx, hp⟩
  change False at hx
  exact hx
```

1. `intro h` — `intro h` で存在を仮定します。
2. `rcases h with ⟨x, hx, hp⟩` — `rcases h with ⟨x, hx, hp⟩` で証人と所属を得ます。
3. `change False at hx` — `change False at hx` で所属の定義を明示します。
4. `exact hx` — `exact hx` で矛盾します。

存在量化は空集合では常に偽です。命題4.3は空集合を除外しなくても成り立ちます。

## 16. 多重量化の否定

量化記号は外側から否定します。変数の順番と所属範囲は変えず、∀ を ∃ に、∃ を ∀ に変えます。

```lean
example {α β : Type*} (A : Set α) (B : Set β) (P : α → β → Prop) : (¬ (∀ x ∈ A, ∃ y ∈ B, P x y)) ↔ (∃ x ∈ A, ∀ y ∈ B, ¬ P x y) := by
  rw [TextII.notBForall]
  simp only [TextII.notBExists]
```

1. `rw [TextII.notBForall]` — `rw [TextII.notBForall]` で外側の全称量化を否定します。
2. `simp only [TextII.notBExists]` — `simp only [TextII.notBExists]` で量化の内側にある存在命題の否定を書き換えます。

simp only は主に指定した規則に限定して簡約します。ここでは2つの量化の否定法則を順に再利用しました。

## 17. 任意の実数には和を0にする相手がある

量化命題の真偽を考えます。任意の x に対し、和を0にする y を選びます。

```lean
example : ∀ x : ℝ, ∃ y : ℝ, x + y = 0 := by
  intro x
  refine ⟨-x, ?_⟩
  ring
```

1. `intro x` — `intro x` で実数を固定します。
2. `refine ⟨-x, ?_⟩` — 反数を選びます。`refine ⟨-x, ?_⟩`。
3. `ring` — `ring` で x+(-x)=0 を示します。

y は x に依存して構いません。この命題は真です。

## 18. 否定文を作ることと真偽の判定

前問の否定は ∃ x, ∀ y, x+y≠0 です。正しく否定した文であっても真とは限りません。その否定文が偽であることを示します。

```lean
example : ¬ (∃ x : ℝ, ∀ y : ℝ, x + y ≠ 0) := by
  intro h
  rcases h with ⟨x, hx⟩
  apply hx (-x)
  ring
```

1. `intro h` — `intro h` で否定文が真だと仮定します。
2. `rcases h with ⟨x, hx⟩` — `rcases h with ⟨x, hx⟩` で証人と全称命題を得ます。
3. `apply hx (-x)` — y=-x の場合の不等号を使います。`apply hx (-x)`。
4. `ring` — `ring` で x+(-x)=0 を示し矛盾します。

否定の形式を正しく作る作業と、その命題の真偽を判定する作業は別です。

## 19. 型全体での全称量化の否定

章末演習の準備です。第12問の所属条件がない場合を証明します。

```lean
example {α : Type*} (P : α → Prop) : (¬ (∀ x : α, P x)) ↔ (∃ x : α, ¬ P x) := by
  constructor
  intro h
  by_contra hnone
  apply h
  intro x
  by_contra hx
  exact hnone ⟨x, hx⟩
  intro h hall
  rcases h with ⟨x, hx⟩
  exact hx (hall x)
```

1. `constructor` — `constructor` で両方向に分けます。
2. `intro h` — `intro h` で全称命題の否定を仮定します。
3. `by_contra hnone` — `by_contra hnone` で反例がないと仮定します。
4. `apply h` — `apply h` で全称命題をゴールにします。
5. `intro x` — `intro x` で任意の元を固定します。
6. `by_contra hx` — `by_contra hx` で P x の否定を仮定します。
7. `exact hnone ⟨x, hx⟩` — 反例を作って矛盾させます。`exact hnone ⟨x, hx⟩`。
8. `intro h hall` — 逆方向です。`intro h hall`。
9. `rcases h with ⟨x, hx⟩` — `rcases h with ⟨x, hx⟩` で反例を取り出します。
10. `exact hx (hall x)` — `exact hx (hall x)` で矛盾します。

この定理を TextII.notAll として再利用します。順方向の背理法は古典論理を用います。

## 20. 型全体での存在量化の否定

第13問から所属条件を除いた形です。後で多重量化の否定に使います。

```lean
example {α : Type*} (P : α → Prop) : (¬ (∃ x : α, P x)) ↔ (∀ x : α, ¬ P x) := by
  constructor
  intro h x hx
  exact h ⟨x, hx⟩
  intro h hex
  rcases hex with ⟨x, hx⟩
  exact h x hx
```

1. `constructor` — `constructor` で2方向に分けます。
2. `intro h x hx` — `intro h x hx` で存在の否定と任意の証人候補、その性質を仮定します。
3. `exact h ⟨x, hx⟩` — `exact h ⟨x, hx⟩` で矛盾します。
4. `intro h hex` — 逆方向です。`intro h hex`。
5. `rcases hex with ⟨x, hx⟩` — `rcases hex with ⟨x, hx⟩` で証人を得ます。
6. `exact h x hx` — `exact h x hx` で矛盾します。

この定理を TextII.notExists として再利用します。

## 21. 演習4.4(1)：実数の平方の命題を否定する

否定文を作る演習です。平方が負になる実数を実際に探す問題ではありません。

```lean
example : (¬ (∀ x : ℝ, 0 ≤ x ^ 2)) ↔ (∃ x : ℝ, x ^ 2 < 0) := by
  rw [TextII.notAll]
  simp only [not_le]
```

1. `rw [TextII.notAll]` — `rw [TextII.notAll]` で全称量化を否定します。
2. `simp only [not_le]` — `simp only [not_le]` で ¬(0≤x²) を x²<0 に変えます。

得られた否定文は偽です。第1問の真偽の証明とは役割が異なります。

## 22. 演習4.4(2)：自然数の最大元の否定

教科書の自然数は1,2,…です。Leanの ℕ は0を含むため、TextII.PosNat := {n : ℕ // 0 < n} を使います。n.val は自然数の値です。

```lean
example : (¬ (∃ n : TextII.PosNat, ∀ m : TextII.PosNat, m.val ≤ n.val)) ↔ (∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val) := by
  rw [TextII.notExists]
  simp only [TextII.notAll, not_le]
```

1. `rw [TextII.notExists]` — `rw [TextII.notExists]` で外側の存在量化を否定します。
2. `simp only [TextII.notAll, not_le]` — `simp only [TextII.notAll, not_le]` で内側の全称量化と不等式を否定します。

∃ n ∀ m が ∀ n ∃ m に変わりました。範囲と変数の順序は維持しています。

## 23. 発展：自然数には最大元がない

第22問で作った否定文は真です。正の自然数は値と正である証明の組なので、n+1 を選ぶには正であることも示します。

```lean
example : ∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val := by
  intro n
  have hm : 0 < n.val + 1 := Nat.zero_lt_succ n.val
  refine ⟨⟨n.val + 1, hm⟩, ?_⟩
  change n.val + 1 > n.val
  omega
```

1. `intro n` — `intro n` で正の自然数を固定します。
2. `have hm : 0 < n.val + 1 := Nat.zero_lt_succ n.val` — `have hm : 0 < n.val + 1 := Nat.zero_lt_succ n.val` で次の自然数の正性を示します。
3. `refine ⟨⟨n.val + 1, hm⟩, ?_⟩` — `refine ⟨⟨n.val + 1, hm⟩, ?_⟩` で正の自然数を証人として選びます。
4. `change n.val + 1 > n.val` — `change n.val + 1 > n.val` で部分型の値の比較に直します。
5. `omega` — `omega` で自然数の不等式を証明します。

内側の ⟨値, 証明⟩ は部分型の元、外側の ⟨証人, 証明⟩ は存在命題を作ります。

## 24. 否定の自動変形：push Not

量化の否定法則を理解した後で、自動化を試します。Mathlibの新しい記法 push Not を使い、仮定の否定を内側へ移します。

```lean
example {α : Type*} (P : α → Prop) (h : ¬ (∀ x : α, P x)) : ∃ x : α, ¬ P x := by
  push Not at h
  exact h
```

1. `push Not at h` — `push Not at h` で仮定の全称量化の否定を存在量化に変形します。
2. `exact h` — 変形された仮定がゴールと一致します。`exact h`。

自動化は変形を実行する手段です。なぜその変形が正しいかは第19問で確認済みです。

## 25. 演習4.4(3)：実数列の収束条件を否定する

総仕上げです。a は正の自然数で添字付けされた実数列、L は極限候補です。収束条件を否定すると、ある正の ε に対し、どの N に対しても N 以降に ε 以上離れた項が存在します。まずは量化の否定と前回の含意の否定を組み合わせます。

```lean
example (a : TextII.PosNat → ℝ) (L : ℝ) :
    (¬ (∀ ε : ℝ, 0 < ε → ∃ N : TextII.PosNat,
      ∀ n : TextII.PosNat, n.val ≥ N.val → |a n - L| < ε)) ↔
    (∃ ε : ℝ, 0 < ε ∧ ∀ N : TextII.PosNat,
      ∃ n : TextII.PosNat, n.val ≥ N.val ∧ |a n - L| ≥ ε) := by
  constructor
  intro h
  rcases (TextII.notAll _).mp h with ⟨ε, hε⟩
  rcases (TextII.negImp _ _).mp hε with ⟨hpos, hN⟩
  refine ⟨ε, hpos, ?_⟩
  intro N
  have hn := (TextII.notExists _).mp hN N
  rcases (TextII.notAll _).mp hn with ⟨n, hn'⟩
  rcases (TextII.negImp _ _).mp hn' with ⟨hge, hbad⟩
  exact ⟨n, hge, (not_lt).mp hbad⟩
  intro h hconv
  rcases h with ⟨ε, hpos, hfail⟩
  rcases hconv ε hpos with ⟨N, hN⟩
  rcases hfail N with ⟨n, hge, hbad⟩
  exact (not_lt.mpr hbad) (hN n hge)
```

1. `constructor` — `constructor` で両方向に分けます。
2. `intro h` — 順方向です。`intro h` で収束条件の否定を仮定します。
3. `rcases (TextII.notAll _).mp h with ⟨ε, hε⟩` — `rcases (TextII.notAll _).mp h with ⟨ε, hε⟩` で外側の全称量化を否定し ε を得ます。
4. `rcases (TextII.negImp _ _).mp hε with ⟨hpos, hN⟩` — `rcases (TextII.negImp _ _).mp hε with ⟨hpos, hN⟩` で含意を否定し、ε の正性と N の存在の否定を得ます。
5. `refine ⟨ε, hpos, ?_⟩` — `refine ⟨ε, hpos, ?_⟩` で ε と正性を渡し残りの条件を示します。
6. `intro N` — `intro N` で任意の正の自然数 N を固定します。
7. `have hn := (TextII.notExists _).mp hN N` — `have hn := (TextII.notExists _).mp hN N` で存在の否定を N に適用します。
8. `rcases (TextII.notAll _).mp hn with ⟨n, hn'⟩` — `rcases (TextII.notAll _).mp hn with ⟨n, hn'⟩` で全称量化を否定し n を得ます。
9. `rcases (TextII.negImp _ _).mp hn' with ⟨hge, hbad⟩` — `rcases (TextII.negImp _ _).mp hn' with ⟨hge, hbad⟩` で n≥N と距離の不等式の否定を得ます。
10. `exact ⟨n, hge, (not_lt).mp hbad⟩` — `exact ⟨n, hge, (not_lt).mp hbad⟩` で n と2条件を渡します。
11. `intro h hconv` — 逆方向です。`intro h hconv` で反例条件と収束を仮定します。
12. `rcases h with ⟨ε, hpos, hfail⟩` — `rcases h with ⟨ε, hpos, hfail⟩` で反例の ε を取り出します。
13. `rcases hconv ε hpos with ⟨N, hN⟩` — `rcases hconv ε hpos with ⟨N, hN⟩` で収束条件から N を得ます。
14. `rcases hfail N with ⟨n, hge, hbad⟩` — `rcases hfail N with ⟨n, hge, hbad⟩` で N 以降の範囲外の項を得ます。
15. `exact (not_lt.mpr hbad) (hN n hge)` — 同じ n の距離が ε 未満かつ ε 以上となり矛盾します。`exact (not_lt.mpr hbad) (hN n hge)`。

否定の条件はすべての項が範囲外であることではありません。どれほど先でも少なくとも一つ範囲外の項があることです。量化の範囲・順序・依存関係を保ち、含意を連言に変えることが重要です。

## 確認テスト（紙で考える）

1. 制限付き全称量化は含意と連言のどちらを使うか。
2. ∀ x : ℝ, ∃ y : ℝ, y > x で y は x に依存できるか。
3. ¬(∀ x ∈ A, ∃ y ∈ B, P x y) を否定を内側に移した形にせよ。
4. 空集合についての全称量化は真か偽か。
5. ¬(n ≥ N → |a n - L| < ε) の同値な形は何か。
6. Lean の ℕ と教科書の自然数の違いは何か。

解答：1. 含意。2. できる。3. ∃ x ∈ A, ∀ y ∈ B, ¬ P x y。4. 真。5. n ≥ N ∧ |a n - L| ≥ ε。6. Lean の ℕ は0を含む。

第25問の別解（量化の構造を把握してから使う）：

```lean
simp only [TextII.notAll, TextII.notExists, TextII.negImp, not_lt]
```

これはゴール全体を簡約する別の証明方針です。ゲームの模範解答では一段ずつ推論する方法を優先しました。
