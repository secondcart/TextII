import Game.Topics.Inference

World "Inference"
Level 12
Title "前件肯定を恒真式として表す"

Introduction "
二つの前提 A と A′ から B を導く推論の妥当性は、古典命題論理では (A ∧ A′) → B が恒真であることと対応します。前件肯定そのものを一つの命題として証明しましょう。
"

/-- 前件肯定を恒真式として表す。 -/
Statement (P Q : Prop) : (P ∧ (P → Q)) → Q := by
  Hint (strict := true) "P と「P ならば Q」がひとまとめに与えられます。まずその連言を受け取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "一つ目の成分が入力、二つ目がその入力から Q へ進む規則です。分けて取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hp, hpq⟩`"
  rcases h with ⟨hp, hpq⟩
  Hint (strict := true) "取り出した規則に、同時に取り出した P を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hpq} {hp}`"
  exact hpq hp

Conclusion "
### 証明を振り返る
P と P → Q を一組にしても、推論の中身は同じです。第二成分の含意に第一成分の証明を渡せば Q が得られます。
"
