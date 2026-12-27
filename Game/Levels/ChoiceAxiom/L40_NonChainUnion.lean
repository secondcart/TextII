import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 40
Title "鎖の条件を外すと和集合はどうなるか"

Introduction "
第35問で使った比較ができないと、何が起きるでしょうか。二つの倍数の集合を見て、和集合のどの二元を足すと外に出るか探してみましょう。
"

/-- 鎖の条件を外すと和集合はどうなるか。 -/
Statement : ¬ TextII.ProperIdeal (TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3) := by
  Hint "和集合が真のイデアルだと仮定し、加法で閉じるという条件を使えるようにします。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "最初の集合に入り、もう一方には入らない整数を一つ挙げられますか。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : (2 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inl ⟨1, by norm_num⟩`"
  have h2 : (2 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inl ⟨1, by norm_num⟩
  Hint (strict := true) "今度は逆の側から、先ほどの数との和がどちらの集合にも入らないように選びましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h3 : (3 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inr ⟨1, by norm_num⟩`"
  have h3 : (3 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inr ⟨1, by norm_num⟩
  Hint (strict := true) "仮定した加法の閉性を二つの所属証明に適用すると、和について何が言えますか。"
  Hint (hidden := true) (strict := true) "入力例　`have h5 := {h}.2.1 2 3 {h2} {h3}`"
  have h5 := h.2.1 2 3 h2 h3
  Hint "得られた和の所属を、二つの整除条件の選言に読み直します。"
  Hint (hidden := true) "入力例　`change (2 : ℤ) ∣ (2 + 3) ∨ (3 : ℤ) ∣ (2 + 3) at {h5}`"
  change (2 : ℤ) ∣ (2 + 3) ∨ (3 : ℤ) ∣ (2 + 3) at h5
  Hint "どちらの整除条件も成り立たないことを計算で確かめましょう。"
  Hint (hidden := true) "入力例　`norm_num at {h5}`"
  norm_num at h5

NewDefinition TextII.choiceMultiples
NewTheorem TextII.nonChainUnionNotIdeal
DisabledTheorem TextII.nonChainUnionNotIdeal

Conclusion "
### 証明を振り返る
例えば 2 は一方の集合に、3 はもう一方に入ります。和の 5 は 2 の倍数でも 3 の倍数でもありません。この二つのイデアルは互いに相手を含まず、和集合は加法で閉じていません。
"
