import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 29
Title "演習11.8-B：同値類は四つの候補に限られる"

Introduction "整数 n とその剰余は合同であり、同値類の等号が得られます。剰余の四つの場合に分けます。"

/-- 演習11.8-B：同値類は四つの候補に限られる。表示された命題を証明してください。 -/
Statement (n : ℤ) : TextII.class4 n = TextII.class4 0 ∨ TextII.class4 n = TextII.class4 1 ∨ TextII.class4 n = TextII.class4 2 ∨ TextII.class4 n = TextII.class4 3 := by
  Hint (strict := true) "n と剰余の合同関係を同値類の等号へ変換します。"
  Hint (hidden := true) "入力例：`have heq : TextII.class4 n = TextII.class4 (n % 4) := (TextII.classEqIff (TextII.modRelEquiv 4) n (n % 4)).mp (TextII.mod4Remainder n)`。変数名は画面に合わせてください。"
  have heq : TextII.class4 n = TextII.class4 (n % 4) := (TextII.classEqIff (TextII.modRelEquiv 4) n (n % 4)).mp (TextII.mod4Remainder n)
  Hint (strict := true) "剰余が四通りのいずれかであることを使います。"
  Hint (hidden := true) "入力例：`have hr := TextII.mod4RemainderCases n`。変数名は画面に合わせてください。"
  have hr := TextII.mod4RemainderCases n
  Hint "剰余の値で四つの場合に分けます。"
  Hint (hidden := true) "入力例：`rcases hr with h0 | h1 | h2 | h3`。変数名は画面に合わせてください。"
  rcases hr with h0 | h1 | h2 | h3
  Hint "剰余0の場合、最初の選言を選びます。"
  Hint (hidden := true) "入力例：`left`。変数名は画面に合わせてください。"
  left
  Hint "heq の剰余を0へ書き換えます。"
  Hint (hidden := true) "入力例：`rw [h0] at heq`。変数名は画面に合わせてください。"
  rw [h0] at heq
  Hint "得られた等号が目標です。"
  Hint (hidden := true) "入力例：`exact heq`。変数名は画面に合わせてください。"
  exact heq
  Hint "剰余1の場合、最初の候補を除きます。"
  Hint (hidden := true) "入力例：`right`。変数名は画面に合わせてください。"
  right
  Hint "二番目の候補を選びます。"
  Hint (hidden := true) "入力例：`left`。変数名は画面に合わせてください。"
  left
  Hint "剰余を1へ書き換えます。"
  Hint (hidden := true) "入力例：`rw [h1] at heq`。変数名は画面に合わせてください。"
  rw [h1] at heq
  Hint "得られた等号を使います。"
  Hint (hidden := true) "入力例：`exact heq`。変数名は画面に合わせてください。"
  exact heq
  Hint "剰余2の場合、最初の候補を除きます。"
  Hint (hidden := true) "入力例：`right`。変数名は画面に合わせてください。"
  right
  Hint "二番目の候補を除きます。"
  Hint (hidden := true) "入力例：`right`。変数名は画面に合わせてください。"
  right
  Hint "三番目の候補を選びます。"
  Hint (hidden := true) "入力例：`left`。変数名は画面に合わせてください。"
  left
  Hint "剰余を2へ書き換えます。"
  Hint (hidden := true) "入力例：`rw [h2] at heq`。変数名は画面に合わせてください。"
  rw [h2] at heq
  Hint "得られた等号を使います。"
  Hint (hidden := true) "入力例：`exact heq`。変数名は画面に合わせてください。"
  exact heq
  Hint "剰余3の場合、最初の候補を除きます。"
  Hint (hidden := true) "入力例：`right`。変数名は画面に合わせてください。"
  right
  Hint "二番目の候補を除きます。"
  Hint (hidden := true) "入力例：`right`。変数名は画面に合わせてください。"
  right
  Hint "四番目の候補を選びます。"
  Hint (hidden := true) "入力例：`right`。変数名は画面に合わせてください。"
  right
  Hint "剰余を3へ書き換えます。"
  Hint (hidden := true) "入力例：`rw [h3] at heq`。変数名は画面に合わせてください。"
  rw [h3] at heq
  Hint "得られた等号を使います。"
  Hint (hidden := true) "入力例：`exact heq`。変数名は画面に合わせてください。"
  exact heq

NewTheorem TextII.mod4Remainder TextII.mod4RemainderCases

Conclusion "四つの候補で全てを尽くしました。まだ相異性の証明が必要です。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 n と剰余の合同関係を同値類の等号へ変換します。 Lean：`have heq : TextII.class4 n = TextII.class4 (n % 4) := (TextII.classEqIff (TextII.modRelEquiv 4) n (n % 4)).mp (TextII.mod4Remainder n)`\n2. 後で利用する中間結果を証明する。 剰余が四通りのいずれかであることを使います。 Lean：`have hr := TextII.mod4RemainderCases n`\n3. 仮定を分解し、必要な証人や条件を取り出す。 剰余の値で四つの場合に分けます。 Lean：`rcases hr with h0 | h1 | h2 | h3`\n4. 選言の左側を示す。 剰余0の場合、最初の選言を選びます。 Lean：`left`\n5. 等式または同値を用いて書き換える。 heq の剰余を0へ書き換えます。 Lean：`rw [h0] at heq`\n6. 得られた証明を現在の結論に適用する。 得られた等号が目標です。 Lean：`exact heq`\n7. 選言の右側を示す。 剰余1の場合、最初の候補を除きます。 Lean：`right`\n8. 選言の左側を示す。 二番目の候補を選びます。 Lean：`left`\n9. 等式または同値を用いて書き換える。 剰余を1へ書き換えます。 Lean：`rw [h1] at heq`\n10. 得られた証明を現在の結論に適用する。 得られた等号を使います。 Lean：`exact heq`\n11. 選言の右側を示す。 剰余2の場合、最初の候補を除きます。 Lean：`right`\n12. 選言の右側を示す。 二番目の候補を除きます。 Lean：`right`\n13. 選言の左側を示す。 三番目の候補を選びます。 Lean：`left`\n14. 等式または同値を用いて書き換える。 剰余を2へ書き換えます。 Lean：`rw [h2] at heq`\n15. 得られた証明を現在の結論に適用する。 得られた等号を使います。 Lean：`exact heq`\n16. 選言の右側を示す。 剰余3の場合、最初の候補を除きます。 Lean：`right`\n17. 選言の右側を示す。 二番目の候補を除きます。 Lean：`right`\n18. 選言の右側を示す。 四番目の候補を選びます。 Lean：`right`\n19. 等式または同値を用いて書き換える。 剰余を3へ書き換えます。 Lean：`rw [h3] at heq`\n20. 得られた証明を現在の結論に適用する。 得られた等号を使います。 Lean：`exact heq`"
