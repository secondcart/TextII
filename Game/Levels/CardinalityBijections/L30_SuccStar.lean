import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 30
Title "自然数の例：A* の元は偶数"

Introduction "各段階が2nの一点集合であるため、その和集合は偶数全体です。"

/-- 自然数の例：A* の元は偶数。 -/
Statement (a : ℕ) : a ∈ TextII.sbStar Nat.succ Nat.succ ↔ ∃ n : ℕ, a = 2 * n := by
  Hint "同値を二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "A* への所属を仮定します。"
  Hint (hidden := true) "入力例：`intro ha`。変数名は画面に合わせてください。"
  intro ha
  Hint "所属する段階を取り出します。"
  Hint (hidden := true) "入力例：`rcases (TextII.sbStarMem Nat.succ Nat.succ a).mp ha with ⟨n, hn⟩`。変数名は画面に合わせてください。"
  rcases (TextII.sbStarMem Nat.succ Nat.succ a).mp ha with ⟨n, hn⟩
  Hint "段階を一点集合に書き換えます。"
  Hint (hidden := true) "入力例：`rw [TextII.succStageExample n] at hn`。変数名は画面に合わせてください。"
  rw [TextII.succStageExample n] at hn
  Hint "偶数である証人 n を選びます。"
  Hint (hidden := true) "入力例：`exact ⟨n, Set.mem_singleton_iff.mp hn⟩`。変数名は画面に合わせてください。"
  exact ⟨n, Set.mem_singleton_iff.mp hn⟩
  Hint "偶数であると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "証人 n と等号を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨n, hn⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨n, hn⟩
  Hint "所属する段階を示す形にします。"
  Hint (hidden := true) "入力例：`apply (TextII.sbStarMem Nat.succ Nat.succ a).mpr`。変数名は画面に合わせてください。"
  apply (TextII.sbStarMem Nat.succ Nat.succ a).mpr
  Hint "段階 n を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨n, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨n, ?_⟩
  Hint "段階の形を書き換えます。"
  Hint (hidden := true) "入力例：`rw [TextII.succStageExample n]`。変数名は画面に合わせてください。"
  rw [TextII.succStageExample n]
  Hint "等号から一点集合への所属を示します。"
  Hint (hidden := true) "入力例：`exact Set.mem_singleton_iff.mpr hn`。変数名は画面に合わせてください。"
  exact Set.mem_singleton_iff.mpr hn

NewTheorem TextII.succStageExample

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値を二方向に分けます。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 A* への所属を仮定します。 Lean：`intro ha`\n3. 仮定を分解し、必要な証人や条件を取り出す。 所属する段階を取り出します。 Lean：`rcases (TextII.sbStarMem Nat.succ Nat.succ a).mp ha with ⟨n, hn⟩`\n4. 等式または同値を用いて書き換える。 段階を一点集合に書き換えます。 Lean：`rw [TextII.succStageExample n] at hn`\n5. 得られた証明を現在の結論に適用する。 偶数である証人 n を選びます。 Lean：`exact ⟨n, Set.mem_singleton_iff.mp hn⟩`\n6. 仮定を置くか、任意の対象を固定する。 偶数であると仮定します。 Lean：`intro h`\n7. 仮定を分解し、必要な証人や条件を取り出す。 証人 n と等号を取り出します。 Lean：`rcases h with ⟨n, hn⟩`\n8. 結論を導く定理の前提を新たな目標とする。 所属する段階を示す形にします。 Lean：`apply (TextII.sbStarMem Nat.succ Nat.succ a).mpr`\n9. 現在のゴールに対応する証明操作を行う。 段階 n を選びます。 Lean：`refine ⟨n, ?_⟩`\n10. 等式または同値を用いて書き換える。 段階の形を書き換えます。 Lean：`rw [TextII.succStageExample n]`\n11. 得られた証明を現在の結論に適用する。 等号から一点集合への所属を示します。 Lean：`exact Set.mem_singleton_iff.mpr hn`"
