import Game.Topics.Connectives

World "Connectives"
Level 11
Title "反例：両方は成り立たないと両方とも成り立たない"

Introduction "
2 は偶数ですが3の倍数ではありません。従って「偶数かつ3の倍数ではない」は真ですが、「偶数でも3の倍数でもない」は偽です。今回は前者と後者の否定を一緒に証明します。
"

/-- 反例：両方は成り立たないと両方とも成り立たない。表示された命題を証明してください。 -/
Statement : ¬ (Even (2 : ℤ) ∧ 3 ∣ (2 : ℤ)) ∧ ¬ (¬ Even (2 : ℤ) ∧ ¬ (3 ∣ (2 : ℤ))) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二つの否定を分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で偶数かつ3の倍数と仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨he, h3⟩` で仮定を分解します。"
  rcases h with ⟨he, h3⟩
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h3} with ⟨k, hk⟩` で 2 = 3 * k という等式を得ます。"
  rcases h3 with ⟨k, hk⟩
  Hint "そのような整数 k は存在しません。 を使います。"
  Hint (hidden := true) "そのような整数 k は存在しません。`omega` を使います。"
  omega
  Hint "次は「偶数でも3の倍数でもない」を否定します。 とします。"
  Hint (hidden := true) "次は「偶数でも3の倍数でもない」を否定します。`intro h` とします。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨hne, hn3⟩` で分けます。"
  rcases h with ⟨hne, hn3⟩
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply {hne}` で偶数性をゴールにします。"
  apply hne
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine ⟨1, ?_⟩` で証人1を選びます。"
  refine ⟨1, ?_⟩
  Hint "具体的な数値を計算する。"
  Hint (hidden := true) "`norm_num` で 2 = 1 + 1 を示します。"
  norm_num



Conclusion "
同じ n = 2 に対して二つの文章の真偽が異なるので、一般に同値ではありません。否定を括弧内に移す際は ∧ と ∨ を入れ替える必要があります。
"
