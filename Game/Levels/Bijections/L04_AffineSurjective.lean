import Game.Topics.Bijections

World "Bijections"
Level 4
Title "一次写像は全射"

Introduction "出力 y を指定されたとき、どの入力から y に到達するかを考えます。"

/-- 一次写像は全射。 -/
Statement : Function.Surjective TextII.affine := by
  Hint "任意の出力 y を取ります。"
  intro y
  Hint "2x+1=y を x について解き、証人を (y-1)/2 と選びます。"
  refine ⟨(y - 1) / 2, ?_⟩
  Hint "affine の定義を展開します。"
  change 2 * ((y - 1) / 2) + 1 = y
  Hint "選んだ証人が実際に y を与えることを計算で確認します。"
  ring


Conclusion "証人を選ぶことが全射性の証明の中心です。"
