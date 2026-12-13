import Game.Topics.Relations

World "Relations"
Level 19
Title "整数の整除関係：推移性"

Introduction "b = a*k, c = b*l なら c = a*(k*l) です。証人の積を選ぶことが重要です。"

/-- 整数の整除関係：推移性。表示された命題を証明してください。 -/
Statement : TextII.RelTrans TextII.dvdRel := by
  Hint "推移性の定義を展開します。"
  unfold TextII.RelTrans
  Hint "三つの整数と二つの整除関係を導入します。"
  intro a b c hab hbc
  Hint "b = a*k を満たす k を取り出します。"
  rcases hab with ⟨k, hk⟩
  Hint "c = b*l を満たす l を取り出します。"
  rcases hbc with ⟨l, hl⟩
  Hint "結論を存在命題に展開します。"
  unfold TextII.dvdRel
  Hint "新しい証人 k*l を選びます。"
  refine ⟨k * l, ?_⟩
  Hint "c を b*l に、b を a*k に書き換えます。"
  rw [hl, hk]
  Hint "積の結合に対応する等式を証明します。"
  ring

NewTheorem TextII.dvdRelRefl

Conclusion "整除の推移性では二つの証人を掛け合わせます。"
