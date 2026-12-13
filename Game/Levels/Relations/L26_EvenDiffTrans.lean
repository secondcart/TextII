import Game.Topics.Relations

World "Relations"
Level 26
Title "演習10.2(4)：推移性"

Introduction "a-b = 2*k, b-c = 2*l なら a-c = 2*(k+l) です。整除関係の推移性と比較してください。"

/-- 演習10.2(4)：推移性。表示された命題を証明してください。 -/
Statement : TextII.RelTrans TextII.evenDiff := by
  Hint "推移性の定義を展開します。"
  unfold TextII.RelTrans
  Hint "三つの整数と二つの関係を導入します。"
  intro a b c hab hbc
  Hint "a-b = 2*k を満たす k を取り出します。"
  rcases hab with ⟨k, hk⟩
  Hint "b-c = 2*l を満たす l を取り出します。"
  rcases hbc with ⟨l, hl⟩
  Hint "結論を存在命題に展開します。"
  unfold TextII.evenDiff
  Hint "二つの差を足すので新しい証人 k+l を選びます。"
  refine ⟨k + l, ?_⟩
  Hint "hk,hl から a-c = 2*(k+l) を線形算術で証明します。"
  omega

NewTheorem TextII.evenDiffNotAntisymm

Conclusion "推移性は成立します。整除では証人の積、偶数差では証人の和を使いました。"
