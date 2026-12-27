import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 17
Title "候補集合から添字を復元する"

Introduction "
第16問の二つの候補集合には共通の元があるかもしれません。集合全体が等しければ、添字まで一致するでしょうか。

いま単射性を調べるのは、添字を候補集合に送る `TextII.adjacentFamily` です。
"

/-- 候補集合から添字を復元する。 -/
Statement : Function.Injective TextII.adjacentFamily := by
  Hint "二つの添字を取り、対応する集合が等しいと仮定しましょう。"
  Hint (hidden := true) "入力例　`intro n m h`"
  intro n m h
  Hint (strict := true) "第16問から、最初の添字が自分の候補集合の元だと分かります。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : {n} ∈ TextII.adjacentFamily {n} := TextII.adjacentChoice {n}`"
  have hn : n ∈ TextII.adjacentFamily n := TextII.adjacentChoice n
  Hint (strict := true) "もう一方の添字についても同じ所属を記録します。"
  Hint (hidden := true) (strict := true) "入力例　`have hm : {m} ∈ TextII.adjacentFamily {m} := TextII.adjacentChoice {m}`"
  have hm : m ∈ TextII.adjacentFamily m := TextII.adjacentChoice m
  Hint "`{hn}` の所属先を等式の右辺に替えましょう。"
  Hint (hidden := true) "入力例　`rw [{h}] at {hn}`"
  rw [h] at hn
  Hint "`{hm}` の所属先は逆向きに書き換えます。"
  Hint (hidden := true) "入力例　`rw [← {h}] at {hm}`"
  rw [← h] at hm
  Hint "`{hn}` の候補集合を、`{m}` から始まる二元集合として書きます。"
  Hint (hidden := true) "入力例　`change {n} ∈ (\{{m}, {m} + 1} : Set ℕ) at {hn}`"
  change n ∈ ({m, m + 1} : Set ℕ) at hn
  Hint "`{hm}` の方はどの添字から始まる集合ですか。"
  Hint (hidden := true) "入力例　`change {m} ∈ (\{{n}, {n} + 1} : Set ℕ) at {hm}`"
  change m ∈ ({n, n + 1} : Set ℕ) at hm
  Hint "挿入と一点集合への所属の二つの補題で `{hn}` を等式の選言にします。"
  Hint (hidden := true) "入力例　`rw [Set.mem_insert_iff, Set.mem_singleton_iff] at {hn}`"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  Hint "`{hm}` も同じ二つの補題で書き換えます。"
  Hint (hidden := true) "入力例　`rw [Set.mem_insert_iff, Set.mem_singleton_iff] at {hm}`"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  Hint "二つの選言を同時に満たす添字の大小関係を `omega` で確かめます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.adjacentInj
DisabledTheorem TextII.adjacentInj

Conclusion "
### 紙の証明
`{n, n + 1} = {m, m + 1}` とします。`n` は右辺に属すので `m ≤ n`、`m` は左辺に属すので `n ≤ m` です。両方を合わせて `n = m` を得ます。共通の元があるという条件だけでは、この結論は出ません。
"
