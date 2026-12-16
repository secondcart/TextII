import Game.Topics.Connectives

World "Connectives"
Level 5
Title "両方真でも選言は真"

Introduction "
6 は偶数であり3の倍数でもあります。`Even n` はある整数 k が存在して n = k + k となる命題、`3 ∣ n` は n = 3 * k となる整数 k が存在する命題です。今回は両方の命題と、それらの選言がすべて真であることを示します。
"

/-- 両方真でも選言は真。表示された命題を証明してください。 -/
Statement : Even (6 : ℤ) ∧ (3 ∣ (6 : ℤ)) ∧ (Even (6 : ℤ) ∨ 3 ∣ (6 : ℤ)) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で偶数性と残りの連言に分けます。"
  constructor
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine ⟨3, ?_⟩` で偶数性の証人3を選びます。"
  refine ⟨3, ?_⟩
  Hint "具体的な数値を計算する。"
  Hint (hidden := true) "`norm_num` で 6 = 3 + 3 を示します。"
  norm_num
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "次の連言を `constructor` で分けます。"
  constructor
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine ⟨2, ?_⟩` で3の倍数であることの証人2を選びます。"
  refine ⟨2, ?_⟩
  Hint "具体的な数値を計算する。"
  Hint (hidden := true) "`norm_num` で等式を示します。"
  norm_num
  Hint "選言の左側を示す。"
  Hint (hidden := true) "選言の左側を `left` で選びます。"
  left
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "再び `refine ⟨3, ?_⟩` とします。"
  refine ⟨3, ?_⟩
  Hint "具体的な数値を計算する。"
  Hint (hidden := true) "`norm_num` で等式を示します。"
  norm_num



Conclusion "
P,Q の真理値の組は (真,真)、(真,偽)、(偽,真)、(偽,偽) の4通りです。連言は最初の組だけ真、選言は最後の組以外すべて真です。今回の6は最初の組に対応します。
"
