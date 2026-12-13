import Game.Levels.Quantifiers.L01_Universal
import Game.Levels.Quantifiers.L02_UniversalApply
import Game.Levels.Quantifiers.L03_ExistsWitness
import Game.Levels.Quantifiers.L04_ExistsApply
import Game.Levels.Quantifiers.L05_UniqueExists
import Game.Levels.Quantifiers.L06_RestrictedForall
import Game.Levels.Quantifiers.L07_RestrictedExists
import Game.Levels.Quantifiers.L08_ForallExists
import Game.Levels.Quantifiers.L09_ExistsForallFalse
import Game.Levels.Quantifiers.L10_SwapForall
import Game.Levels.Quantifiers.L11_SwapExists
import Game.Levels.Quantifiers.L12_NotBoundedForall
import Game.Levels.Quantifiers.L13_NotBoundedExists
import Game.Levels.Quantifiers.L14_EmptyForall
import Game.Levels.Quantifiers.L15_EmptyExists
import Game.Levels.Quantifiers.L16_NestedNegation
import Game.Levels.Quantifiers.L17_AdditiveInverse
import Game.Levels.Quantifiers.L18_NegatedInverseFalse
import Game.Levels.Quantifiers.L19_NotForall
import Game.Levels.Quantifiers.L20_NotExists
import Game.Levels.Quantifiers.L21_SquareNegation
import Game.Levels.Quantifiers.L22_NoMaximumNegation
import Game.Levels.Quantifiers.L23_NoMaximumWitness
import Game.Levels.Quantifiers.L24_PushNegation
import Game.Levels.Quantifiers.L25_SequenceNegation

World "Quantifiers"
Title "量化記号"
Introduction "
### 第4回：量化記号
全称量化と存在量化を学び、変数の動く範囲、証人の依存関係、否定の順序を意識しましょう。

- 第1〜7問：全称・存在・一意存在・制限付き量化
- 第8〜11問：量化順序と証人の依存関係
- 第12〜16問：量化の否定、空集合、多重量化
- 第17〜20問：否定の真偽と型全体の否定法則
- 第21〜25問：章末演習4.4、正の自然数、否定の自動化、収束条件の否定

全称量化の所属条件には含意、存在量化の所属条件には連言を使います。Lean の ℕ は0を含むため、後半では正の自然数の部分型 TextII.PosNat を使います。Typewriter では先頭のゴールから一手ずつ処理します。
"
Conclusion "
第4回をクリアしました。量化の範囲と順序、証人の依存関係、否定の変形を説明できるか確認しましょう。次のテーマは恒真式と推論です（この版には未収録）。
"
