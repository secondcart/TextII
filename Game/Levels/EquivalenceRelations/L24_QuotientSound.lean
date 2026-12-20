import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 24
Title "商型：同値な代表元から作った商の元は等しい"

Introduction "
整数上の法 3 の合同関係と、それが同値関係である証明を `TextII.modSetoid 3` にまとめます。これを使って、互いに合同な整数を一つの元として扱う商型 `TextII.ModThree` を作ります。

`TextII.q3 a` は整数 a から商の元を作ります。`unfold TextII.q3` の後、`Quotient.mk _ a` は画面では `⟦a⟧` と表示されます。`⟦1⟧ = ⟦4⟧` は、1 と 4 が同じ商の元を表すという意味です。

`apply Quotient.sound` の後の `1 ≈ 4` は、この `Setoid` が定める関係です。ここでは `TextII.modRel 3 1 4` を意味します。第2問の合同の証明を思い出しましょう。
"

/-- 商型：同値な代表元から作った商の元は等しい。 -/
Statement : TextII.q3 1 = TextII.q3 4 := by
  Hint "商の元を作る写像の定義を開き、両辺の代表元を確認しましょう。"
  Hint (hidden := true) "入力例　`unfold TextII.q3`"
  unfold TextII.q3
  Hint "`⟦1⟧ = ⟦4⟧` を示すには、代表元についてどんな関係を示せばよいですか。"
  Hint (hidden := true) "入力例　`apply Quotient.sound`"
  apply Quotient.sound
  Hint "画面の `1 ≈ 4` を、法 3 の合同を表す `TextII.modRel` で書き直しましょう。"
  Hint (hidden := true) "入力例　`change TextII.modRel 3 1 4`"
  change TextII.modRel 3 1 4
  Hint "1 − 4 は 3 の何倍ですか。第2問と同じ順に差を取ります。"
  Hint (hidden := true) "入力例　`refine ⟨-1, ?_⟩`"
  refine ⟨-1, ?_⟩
  Hint "整数の等式を確認します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewDefinition Setoid Quotient TextII.modSetoid TextII.ModThree TextII.q3
NewTheorem Quotient.sound TextII.partitionRoundTrip

Conclusion "
### 紙の証明
1 − 4 = 3 × (−1) なので 1 と 4 は法 3 で合同です。整数としては `1 ≠ 4` ですが、商型では `⟦1⟧ = ⟦4⟧` です。代表元を取り替えても同じ商の元を表せます。
"
