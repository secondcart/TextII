import Game.Topics.Connectives

World "Connectives"
Level 12
Title "演習2.4(1)：連言"

Introduction "
ここからは章末演習です。P(n) を n が偶数、Q(n) を n が3の倍数とします。まず P(n) ∧ Q(n) を日本語で読んでから証明しましょう。
"

/-- 演習2.4(1)：連言。表示された命題を証明してください。 -/
Statement (n : ℤ) (he : Even n) (h3 : 3 ∣ n) : Even n ∧ 3 ∣ n := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "最も外側は ∧ です。`constructor` を使います。"
  constructor
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "偶数性には `exact {he}` を使います。"
  exact he
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "3の倍数性には `exact {h3}` を使います。"
  exact h3



Conclusion "
「n は偶数かつ3の倍数である」。両方を示す必要があります。
"
