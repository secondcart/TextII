import Game.Topics.Relations

World "Relations"
Level 16
Title "整数の整除関係：成立"

Introduction "dvdRel a b は、ある整数 k が存在して b = a*k となることです。数学の a ∣ b と同じ意味です。"

/-- 整数の整除関係：成立。表示された命題を証明してください。 -/
Statement : TextII.dvdRel 2 6 := by
  Hint "整除の定義を存在命題に展開します。"
  unfold TextII.dvdRel
  Hint "6 = 2*3 なので証人 3 を選びます。"
  refine ⟨3, ?_⟩
  Hint "残りの等式を計算で証明します。"
  norm_num

NewDefinition TextII.dvdRel

Conclusion "整除の証明では商に当たる整数を証人として与えます。"
