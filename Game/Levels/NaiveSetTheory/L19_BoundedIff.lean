import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 19
Title "R が A に属すると仮定したら"

Introduction "
第18問で `R ∉ R` が分かりました。ここから逆に `R ∈ R` を導くには、どんな条件が足りませんか。

`hRA : E R A` を追加します。同値のどちらの向きで、この仮定を使うかに注目してください。
"

/-- R が A に属すると仮定したら。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) (hRA : E R A) : E R R ↔ ¬ E R R := by
  Hint "第18問で使った向きと、追加の条件が効く向きを分けましょう。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "順方向ではまず `{R}` の自己所属を仮定します。"
  Hint (hidden := true) "入力例　`intro hRR`"
  intro hRR
  Hint (strict := true) "限定された条件を `{R}` 自身に当てはめ、`{hRR}` から二つの事実を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h : {E} {R} {A} ∧ ¬ {E} {R} {R} := ({hR} {R}).mp {hRR}`"
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  Hint "連言 `{h}` のうち、自己所属について述べている方を選びましょう。"
  Hint (hidden := true) "入力例　`exact {h}.2`"
  exact h.2
  Hint "逆方向では、`{R}` が自分自身に属さないと仮定します。"
  Hint (hidden := true) "入力例　`intro hnRR`"
  intro hnRR
  Hint (strict := true) "`{hnRR}` はすでにあります。所属条件の前半に使える追加の仮定はどれでしょうか。"
  Hint (hidden := true) (strict := true) "入力例　`have h : {E} {R} {A} ∧ ¬ {E} {R} {R} := ⟨{hRA}, {hnRR}⟩`"
  have h : E R A ∧ ¬ E R R := ⟨hRA, hnRR⟩
  Hint "組み立てた `{h}` を `{hR} {R}` の逆方向に渡すと、自己所属が戻ります。"
  Hint (hidden := true) "入力例　`exact ({hR} {R}).mpr {h}`"
  exact (hR R).mpr h

NewTheorem TextII.boundedRussellIff
DisabledTheorem TextII.boundedRussellIff

Conclusion "
### 証明を振り返る
`R ∈ R` から `R ∉ R` へは第18問と同じ推論で進めます。逆向きでは `R ∈ A` と `R ∉ R` を組にして、限定条件から `R ∈ R` を得ます。二方向を別々に証明したので、排中律は不要です。
"
