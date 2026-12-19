import Game.Levels.SetFamilies.L01_SingletonFamily
import Game.Levels.SetFamilies.L02_UnionMembership
import Game.Levels.SetFamilies.L03_InterMembership
import Game.Levels.SetFamilies.L04_UnionIntro
import Game.Levels.SetFamilies.L05_UnionElim
import Game.Levels.SetFamilies.L06_InterIntro
import Game.Levels.SetFamilies.L07_InterElim
import Game.Levels.SetFamilies.L08_SubsetUnion
import Game.Levels.SetFamilies.L09_InterSubset
import Game.Levels.SetFamilies.L10_EmptyUnion
import Game.Levels.SetFamilies.L11_EmptyInter
import Game.Levels.SetFamilies.L12_RelativeEmptyUnion
import Game.Levels.SetFamilies.L13_RelativeEmptyInter
import Game.Levels.SetFamilies.L14_Archimedean
import Game.Levels.SetFamilies.L15_PositiveIndexGt
import Game.Levels.SetFamilies.L16_IndexCastPos
import Game.Levels.SetFamilies.L17_RadiusPos
import Game.Levels.SetFamilies.L18_RadiusLt
import Game.Levels.SetFamilies.L19_CenteredOpenInter
import Game.Levels.SetFamilies.L20_PositiveOpenInter
import Game.Levels.SetFamilies.L21_ComplUnion
import Game.Levels.SetFamilies.L22_ComplInter
import Game.Levels.SetFamilies.L23_RelativeComplUnion
import Game.Levels.SetFamilies.L24_RelativeComplInter
import Game.Levels.SetFamilies.L25_ClosedUnion
import Game.Levels.SetFamilies.L26_RayInter
import Game.Levels.SetFamilies.L27_ReuseCompl

World "SetFamilies"
Title "第8回　集合族と添字"
Introduction "
### 第8回：集合族と添字
集合族 `A : ι → Set α` を扱います。和集合への所属は存在量化、共通部分への所属は全称量化です。第4回の量化記号と第7回の集合演算を組み合わせます。
第1〜9問は集合族の定義と基本包含、第10〜13問は空の添字型と全体集合、第14〜20問は Archimedes 性と開区間、第21〜24問は無限個の De Morgan の法則、第25〜27問は Archimedes 性と補集合の応用です。
Typewriterでは一手ずつ実行し、複数のゴールは先頭から順に解きます。正の自然数には既習の `PosNat` の別名 `PositiveIndex` を使います。
"
Conclusion "
### 集合族と量化記号

和集合への所属は存在量化、共通部分への所属は全称量化です。和集合では必要な添字を一つ選び、共通部分では任意の添字に応じます。`fun i => ...` で添字に応じた新しい集合族を作れます。

### 空の添字型

添字が存在しなければ、和集合は空集合、共通部分は型全体です。基準となる集合 U がある相対的な定義では、共通部分は U になります。

### Archimedes 性

任意の実数より大きな正の自然数を選べることから、半径をいくらでも小さくできます。第19・20問では開区間の共通部分を調べ、第25・26問では大きい添字を選んで実数全体を覆うことや、共通部分が空になることを示しました。

### 排中律を使う箇所

第19問と第24問の順方向では `by_contra`、第22問の順方向では全称の否定の定理を通じて排中律を使います。第27問もこれらの定理を再利用するため古典論理に依存します。一方、第20・21・23・25・26問は排中律を使わず証明できます。

次に学べるのは第9回「冪集合と直積」です。
"
