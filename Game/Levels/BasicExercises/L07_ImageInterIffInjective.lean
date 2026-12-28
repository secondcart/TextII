import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 7
Title "共通部分の像で単射を特徴づける"

Introduction "
第5問と第6問を組み合わせると、集合の像だけを使って単射をどう特徴づけられますか。両辺のどちらを仮定するかで、使う定理が変わります。
"

/-- 共通部分の像で単射を特徴づける。 -/
Statement {α β : Type*} (f : α → β) : (∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) ↔ Function.Injective f := by
  Hint "同値を順方向と逆方向に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "任意の二集合についての等式から単射性を導いたのはどちらの問題でしょうか。"
  Hint (hidden := true) "入力例　`exact TextII.injOfImageInter {f}`"
  exact TextII.injOfImageInter f
  Hint "逆方向では単射性を仮定してから、二集合を受け取ります。"
  Hint (hidden := true) "入力例　`intro hf S T`"
  intro hf S T
  Hint "単射のもとでの等式を第5問から得ます。"
  Hint (hidden := true) "入力例　`exact TextII.reviewImageInterOfInj {f} {hf} {S} {T}`"
  exact TextII.reviewImageInterOfInj f hf S T

NewTheorem TextII.injOfImageInter

Conclusion "
### 紙の証明
任意の二集合で共通部分の像が像の共通部分に等しければ、第6問の一点集合の議論により単射です。逆に単射なら、第5問によりすべての二集合で等式が成立します。
"
