import Game.Topics.Connectives

World "Connectives"
Level 11
Title "反例：両方は成り立たないと両方とも成り立たない"

Introduction "
2 は偶数ですが3の倍数ではありません。従って「偶数かつ3の倍数ではない」は真ですが、「偶数でも3の倍数でもない」は偽です。今回は前者と後者の否定を一緒に証明します。
"

/-- 反例：両方は成り立たないと両方とも成り立たない。表示された命題を証明してください。 -/
Statement : ¬ (Even (2 : ℤ) ∧ 3 ∣ (2 : ℤ)) ∧ ¬ (¬ Even (2 : ℤ) ∧ ¬ (3 ∣ (2 : ℤ))) := by
  Hint "`constructor` で二つの否定を分けます。"
  constructor
  Hint "`intro h` で偶数かつ3の倍数と仮定します。"
  intro h
  Hint "`rcases {h} with ⟨he, h3⟩` で仮定を分解します。"
  rcases h with ⟨he, h3⟩
  Hint "`rcases {h3} with ⟨k, hk⟩` で 2 = 3 * k という等式を得ます。"
  rcases h3 with ⟨k, hk⟩
  Hint "そのような整数 k は存在しません。`omega` を使います。"
  omega
  Hint "次は「偶数でも3の倍数でもない」を否定します。`intro h` とします。"
  intro h
  Hint "`rcases {h} with ⟨hne, hn3⟩` で分けます。"
  rcases h with ⟨hne, hn3⟩
  Hint "`apply {hne}` で偶数性をゴールにします。"
  apply hne
  Hint "`refine ⟨1, ?_⟩` で証人1を選びます。"
  refine ⟨1, ?_⟩
  Hint "`norm_num` で 2 = 1 + 1 を示します。"
  norm_num



Conclusion "
同じ n = 2 に対して二つの文章の真偽が異なるので、一般に同値ではありません。否定を括弧内に移す際は ∧ と ∨ を入れ替える必要があります。
"
