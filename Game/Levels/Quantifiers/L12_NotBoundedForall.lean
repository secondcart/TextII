import Game.Topics.Quantifiers

World "Quantifiers"
Level 12
Title "全称量化の否定：反例が存在する"

Introduction "
全称の否定を、集合 `A` の中に反例があるという形に直します。「全員が合格したわけではない」と聞いたとき、少なくとも一人について何が分かるでしょうか。
"

/-- 全称量化の否定：反例が存在する。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∀ x ∈ A, P x)) ↔ (∃ x ∈ A, ¬ P x) := by
  Hint "A 全体で成立することの否定と、A の中に反例があることを両方向で結びます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "A のすべての元で P が成立するわけではないと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "反例の存在を示すため、A の中に反例がないと仮定しましょう。"
  Hint (hidden := true) "入力例　`by_contra hnone`"
  by_contra hnone
  Hint (strict := true) "最初の否定と衝突させるには、A のすべての元で P を示せば十分です。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h}`"
  apply h
  Hint "A の元を一つ選び、その所属の証明も受け取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "この元で P が偽だとしたら、この元自身が反例になります。"
  Hint (hidden := true) "入力例　`by_contra hpx`"
  by_contra hpx
  Hint "この元、A への所属、P の否定がそろいました。反例はないという仮定に反します。"
  Hint (hidden := true) "入力例　`exact {hnone} ⟨{x}, {hx}, {hpx}⟩`"
  exact hnone ⟨x, hx, hpx⟩
  Hint "逆向きでは、反例の存在と A の全域での成立を同時に仮定します。"
  Hint (hidden := true) "入力例　`intro h hall`"
  intro h hall
  Hint "反例となる元を、その所属と P の否定とともに取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨x, hx, hpx⟩`"
  rcases h with ⟨x, hx, hpx⟩
  Hint "全域の主張をその元に使えば P が得られ、いま取り出した否定と矛盾します。"
  Hint (hidden := true) "入力例　`exact {hpx} ({hall} {x} {hx})`"
  exact hpx (hall x hx)

Conclusion "
### 紙の証明
`A` のすべての元が `P` を満たすわけではないとします。仮に反例がないとしましょう。任意の `x ∈ A` について、もし `¬ P x` なら `x` 自身が反例になります。したがって `P x` です。これではすべての元が `P` を満たし、最初の仮定に反します。よって反例が存在します。

この順方向では、反例の存在を示すときと `P x` を示すときに、排中律に基づく古典論理の背理法 `by_contra` を計2回使いました。

逆方向では、反例を一つ取り、全称命題をその元に適用すれば矛盾します。こちらに排中律は要りません。
"
