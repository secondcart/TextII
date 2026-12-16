import Game.Topics.Quantifiers

World "Quantifiers"
Level 12
Title "全称量化の否定：反例が存在する"

Introduction "
量化記号の否定の第一式です。左から右には古典論理の背理法を用い、反例がないと仮定して元の全称命題を導きます。
"

/-- 全称量化の否定：反例が存在する。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∀ x ∈ A, P x)) ↔ (∃ x ∈ A, ¬ P x) := by
  Hint (strict := true) "A 全体で成立することの否定と、A の中に反例があることを両方向で結びます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "A のすべての元で P が成立するわけではないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "反例の存在を示すため、A の中に反例がないと仮定しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hnone`"
  by_contra hnone
  Hint (strict := true) "最初の否定と衝突させるには、A のすべての元で P を示せば十分です。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h}`"
  apply h
  Hint (strict := true) "A の元を一つ選び、その所属の証明も受け取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "この元で P が偽だとしたら、この元自身が反例になります。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hpx`"
  by_contra hpx
  Hint (strict := true) "この元、A への所属、P の否定がそろいました。反例はないという仮定に反します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hnone} ⟨{x}, {hx}, {hpx}⟩`"
  exact hnone ⟨x, hx, hpx⟩
  Hint (strict := true) "逆向きでは、反例の存在と A の全域での成立を同時に仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h hall`"
  intro h hall
  Hint (strict := true) "反例となる元を、その所属と P の否定とともに取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨x, hx, hpx⟩`"
  rcases h with ⟨x, hx, hpx⟩
  Hint (strict := true) "全域の主張をその元に使えば P が得られ、いま取り出した否定と矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hpx} ({hall} {x} {hx})`"
  exact hpx (hall x hx)

Conclusion "
### 紙の証明
すべての元が条件を満たすことを否定します。反例が一つもないなら集合の任意の元が条件を満たすので矛盾します。逆に反例があれば、全称命題をその元に適用して矛盾が得られます。
"
