module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows1
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows2
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows3
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows4
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows5
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows6
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows7
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows8
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows9
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows10
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows11
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows12
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows13
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows14
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows15
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows16
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows17
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows18
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows19
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows20
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows21
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows22
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows23
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows24
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows25
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows26
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows27
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows28
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows29
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows30
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows31
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows32
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows33
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows34
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows35
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows36
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows37
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows38
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows39
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows40
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows41
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows42
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows43
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows44
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows45
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows46
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows47
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows48
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows49
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows50
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows51
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows52
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows53
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows54
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows55
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows56
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows57
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows58
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows59
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows60
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows61
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows62
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData.Rows63
public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes

/-! The complete three trees of 372 sign splits. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open Cover SignTrace
open TwoLowerThreeTop (Step conclusions)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def path : ℕ → List SFact
  | 0 => pathUTTmmmmm
  | 1 => pathUTTmmmmp
  | 2 => pathUTTmmmpmmmm
  | 3 => pathUTTmmmpmmmp
  | 4 => pathUTTmmmpmmp
  | 5 => pathUTTmmmpmp
  | 6 => pathUTTmmmpp
  | 7 => pathUTTmmpmm
  | 8 => pathUTTmmpmp
  | 9 => pathUTTmmppmm
  | 10 => pathUTTmmppmp
  | 11 => pathUTTmmppp
  | 12 => pathUTTmpmm
  | 13 => pathUTTmpmpmmmm
  | 14 => pathUTTmpmpmmmp
  | 15 => pathUTTmpmpmmp
  | 16 => pathUTTmpmpmp
  | 17 => pathUTTmpmpp
  | 18 => pathUTTmppm
  | 19 => pathUTTmpppmmm
  | 20 => pathUTTmpppmmp
  | 21 => pathUTTmpppmp
  | 22 => pathUTTmpppp
  | 23 => pathUTTpmmmm
  | 24 => pathUTTpmmmpmmmmmmm
  | 25 => pathUTTpmmmpmmmmmmp
  | 26 => pathUTTpmmmpmmmmmp
  | 27 => pathUTTpmmmpmmmmp
  | 28 => pathUTTpmmmpmmmp
  | 29 => pathUTTpmmmpmmp
  | 30 => pathUTTpmmmpmp
  | 31 => pathUTTpmmmpp
  | 32 => pathUTTpmmpmmmmmmmmmmmmm
  | 33 => pathUTTpmmpmmmmmmmmmmmmp
  | 34 => pathUTTpmmpmmmmmmmmmmmp
  | 35 => pathUTTpmmpmmmmmmmmmmpm
  | 36 => pathUTTpmmpmmmmmmmmmmpp
  | 37 => pathUTTpmmpmmmmmmmmmp
  | 38 => pathUTTpmmpmmmmmmmmp
  | 39 => pathUTTpmmpmmmmmmmpmmm
  | 40 => pathUTTpmmpmmmmmmmpmmp
  | 41 => pathUTTpmmpmmmmmmmpmpm
  | 42 => pathUTTpmmpmmmmmmmpmppm
  | 43 => pathUTTpmmpmmmmmmmpmpppm
  | 44 => pathUTTpmmpmmmmmmmpmpppp
  | 45 => pathUTTpmmpmmmmmmmpp
  | 46 => pathUTTpmmpmmmmmmpm
  | 47 => pathUTTpmmpmmmmmmppm
  | 48 => pathUTTpmmpmmmmmmppp
  | 49 => pathUTTpmmpmmmmmp
  | 50 => pathUTTpmmpmmmmpmmmmm
  | 51 => pathUTTpmmpmmmmpmmmmp
  | 52 => pathUTTpmmpmmmmpmmmp
  | 53 => pathUTTpmmpmmmmpmmp
  | 54 => pathUTTpmmpmmmmpmp
  | 55 => pathUTTpmmpmmmmpp
  | 56 => pathUTTpmmpmmmp
  | 57 => pathUTTpmmpmmp
  | 58 => pathUTTpmmpmp
  | 59 => pathUTTpmmpp
  | 60 => pathUTTpmpmmmmmm
  | 61 => pathUTTpmpmmmmmp
  | 62 => pathUTTpmpmmmmp
  | 63 => pathUTTpmpmmmp
  | 64 => pathUTTpmpmmpmmm
  | 65 => pathUTTpmpmmpmmpm
  | 66 => pathUTTpmpmmpmmpp
  | 67 => pathUTTpmpmmpmp
  | 68 => pathUTTpmpmmpp
  | 69 => pathUTTpmpmpmmmm
  | 70 => pathUTTpmpmpmmmpmmm
  | 71 => pathUTTpmpmpmmmpmmp
  | 72 => pathUTTpmpmpmmmpmp
  | 73 => pathUTTpmpmpmmmpp
  | 74 => pathUTTpmpmpmmp
  | 75 => pathUTTpmpmpmp
  | 76 => pathUTTpmpmpp
  | 77 => pathUTTpmppmmmmmm
  | 78 => pathUTTpmppmmmmmp
  | 79 => pathUTTpmppmmmmpmmm
  | 80 => pathUTTpmppmmmmpmmp
  | 81 => pathUTTpmppmmmmpmp
  | 82 => pathUTTpmppmmmmpp
  | 83 => pathUTTpmppmmmp
  | 84 => pathUTTpmppmmp
  | 85 => pathUTTpmppmpm
  | 86 => pathUTTpmppmpp
  | 87 => pathUTTpmppp
  | 88 => pathUTTppmmm
  | 89 => pathUTTppmmpmmmmmm
  | 90 => pathUTTppmmpmmmmmp
  | 91 => pathUTTppmmpmmmmp
  | 92 => pathUTTppmmpmmmp
  | 93 => pathUTTppmmpmmp
  | 94 => pathUTTppmmpmp
  | 95 => pathUTTppmmpp
  | 96 => pathUTTppmpmmmmmmmmmmmm
  | 97 => pathUTTppmpmmmmmmmmmmmp
  | 98 => pathUTTppmpmmmmmmmmmmp
  | 99 => pathUTTppmpmmmmmmmmmp
  | 100 => pathUTTppmpmmmmmmmmp
  | 101 => pathUTTppmpmmmmmmmp
  | 102 => pathUTTppmpmmmmmmpmmm
  | 103 => pathUTTppmpmmmmmmpmmp
  | 104 => pathUTTppmpmmmmmmpmp
  | 105 => pathUTTppmpmmmmmmpp
  | 106 => pathUTTppmpmmmmmpmm
  | 107 => pathUTTppmpmmmmmpmp
  | 108 => pathUTTppmpmmmmmpp
  | 109 => pathUTTppmpmmmmp
  | 110 => pathUTTppmpmmmp
  | 111 => pathUTTppmpmmpm
  | 112 => pathUTTppmpmmpp
  | 113 => pathUTTppmpmp
  | 114 => pathUTTppmpp
  | 115 => pathUTTpppmmmmmmm
  | 116 => pathUTTpppmmmmmmp
  | 117 => pathUTTpppmmmmmp
  | 118 => pathUTTpppmmmmp
  | 119 => pathUTTpppmmmp
  | 120 => pathUTTpppmmpmmmmm
  | 121 => pathUTTpppmmpmmmmp
  | 122 => pathUTTpppmmpmmmp
  | 123 => pathUTTpppmmpmmpm
  | 124 => pathUTTpppmmpmmpp
  | 125 => pathUTTpppmmpmp
  | 126 => pathUTTpppmmpp
  | 127 => pathUTTpppmpmmmmmmm
  | 128 => pathUTTpppmpmmmmmmp
  | 129 => pathUTTpppmpmmmmmp
  | 130 => pathUTTpppmpmmmmp
  | 131 => pathUTTpppmpmmmp
  | 132 => pathUTTpppmpmmp
  | 133 => pathUTTpppmpmp
  | 134 => pathUTTpppmpp
  | 135 => pathUTTppppmmmmmmmmm
  | 136 => pathUTTppppmmmmmmmmp
  | 137 => pathUTTppppmmmmmmmp
  | 138 => pathUTTppppmmmmmmp
  | 139 => pathUTTppppmmmmmpm
  | 140 => pathUTTppppmmmmmpp
  | 141 => pathUTTppppmmmmp
  | 142 => pathUTTppppmmmp
  | 143 => pathUTTppppmmp
  | 144 => pathUTTppppmp
  | 145 => pathUTTppppp
  | 146 => pathTUTmmm
  | 147 => pathTUTmmpmmmmmm
  | 148 => pathTUTmmpmmmmmp
  | 149 => pathTUTmmpmmmmp
  | 150 => pathTUTmmpmmmp
  | 151 => pathTUTmmpmmp
  | 152 => pathTUTmmpmp
  | 153 => pathTUTmmpp
  | 154 => pathTUTmpmm
  | 155 => pathTUTmpmp
  | 156 => pathTUTmppmm
  | 157 => pathTUTmppmp
  | 158 => pathTUTmppp
  | 159 => pathTUTpmmm
  | 160 => pathTUTpmmpmmmmmmm
  | 161 => pathTUTpmmpmmmmmmp
  | 162 => pathTUTpmmpmmmmmp
  | 163 => pathTUTpmmpmmmmp
  | 164 => pathTUTpmmpmmmp
  | 165 => pathTUTpmmpmmp
  | 166 => pathTUTpmmpmp
  | 167 => pathTUTpmmpp
  | 168 => pathTUTpmpm
  | 169 => pathTUTpmppmmmmm
  | 170 => pathTUTpmppmmmmp
  | 171 => pathTUTpmppmmmp
  | 172 => pathTUTpmppmmp
  | 173 => pathTUTpmppmp
  | 174 => pathTUTpmppp
  | 175 => pathTUTppmmm
  | 176 => pathTUTppmmp
  | 177 => pathTUTppmpmmmmmmmmmmmm
  | 178 => pathTUTppmpmmmmmmmmmmmp
  | 179 => pathTUTppmpmmmmmmmmmmp
  | 180 => pathTUTppmpmmmmmmmmmp
  | 181 => pathTUTppmpmmmmmmmmp
  | 182 => pathTUTppmpmmmmmmmp
  | 183 => pathTUTppmpmmmmmmpmmmmm
  | 184 => pathTUTppmpmmmmmmpmmmmp
  | 185 => pathTUTppmpmmmmmmpmmmp
  | 186 => pathTUTppmpmmmmmmpmmp
  | 187 => pathTUTppmpmmmmmmpmpmm
  | 188 => pathTUTppmpmmmmmmpmpmpm
  | 189 => pathTUTppmpmmmmmmpmpmpp
  | 190 => pathTUTppmpmmmmmmpmpp
  | 191 => pathTUTppmpmmmmmmppm
  | 192 => pathTUTppmpmmmmmmpppm
  | 193 => pathTUTppmpmmmmmmppppm
  | 194 => pathTUTppmpmmmmmmppppp
  | 195 => pathTUTppmpmmmmmpmmm
  | 196 => pathTUTppmpmmmmmpmmp
  | 197 => pathTUTppmpmmmmmpmpm
  | 198 => pathTUTppmpmmmmmpmpp
  | 199 => pathTUTppmpmmmmmppm
  | 200 => pathTUTppmpmmmmmpppm
  | 201 => pathTUTppmpmmmmmppppm
  | 202 => pathTUTppmpmmmmmpppppm
  | 203 => pathTUTppmpmmmmmpppppp
  | 204 => pathTUTppmpmmmmp
  | 205 => pathTUTppmpmmmp
  | 206 => pathTUTppmpmmp
  | 207 => pathTUTppmpmp
  | 208 => pathTUTppmpp
  | 209 => pathTUTpppmmm
  | 210 => pathTUTpppmmp
  | 211 => pathTUTpppmp
  | 212 => pathTUTppppmmmmmmmm
  | 213 => pathTUTppppmmmmmmmp
  | 214 => pathTUTppppmmmmmmpm
  | 215 => pathTUTppppmmmmmmpp
  | 216 => pathTUTppppmmmmmpmm
  | 217 => pathTUTppppmmmmmpmpm
  | 218 => pathTUTppppmmmmmpmpp
  | 219 => pathTUTppppmmmmmppm
  | 220 => pathTUTppppmmmmmpppm
  | 221 => pathTUTppppmmmmmpppp
  | 222 => pathTUTppppmmmmp
  | 223 => pathTUTppppmmmp
  | 224 => pathTUTppppmmp
  | 225 => pathTUTppppmp
  | 226 => pathTUTppppp
  | 227 => pathTTUmmmm
  | 228 => pathTTUmmmp
  | 229 => pathTTUmmpmmmmmmmm
  | 230 => pathTTUmmpmmmmmmmp
  | 231 => pathTTUmmpmmmmmmpmm
  | 232 => pathTTUmmpmmmmmmpmpmmm
  | 233 => pathTTUmmpmmmmmmpmpmmp
  | 234 => pathTTUmmpmmmmmmpmpmp
  | 235 => pathTTUmmpmmmmmmpmpp
  | 236 => pathTTUmmpmmmmmmppm
  | 237 => pathTTUmmpmmmmmmpppm
  | 238 => pathTTUmmpmmmmmmpppp
  | 239 => pathTTUmmpmmmmmpm
  | 240 => pathTTUmmpmmmmmppm
  | 241 => pathTTUmmpmmmmmpppm
  | 242 => pathTTUmmpmmmmmppppmm
  | 243 => pathTTUmmpmmmmmppppmp
  | 244 => pathTTUmmpmmmmmpppppm
  | 245 => pathTTUmmpmmmmmppppppm
  | 246 => pathTTUmmpmmmmmpppppppm
  | 247 => pathTTUmmpmmmmmpppppppp
  | 248 => pathTTUmmpmmmmpmm
  | 249 => pathTTUmmpmmmmpmpm
  | 250 => pathTTUmmpmmmmpmppm
  | 251 => pathTTUmmpmmmmpmpppm
  | 252 => pathTTUmmpmmmmpmpppp
  | 253 => pathTTUmmpmmmmpp
  | 254 => pathTTUmmpmmmp
  | 255 => pathTTUmmpmmpmmm
  | 256 => pathTTUmmpmmpmmp
  | 257 => pathTTUmmpmmpmp
  | 258 => pathTTUmmpmmpp
  | 259 => pathTTUmmpmp
  | 260 => pathTTUmmpp
  | 261 => pathTTUmpmmm
  | 262 => pathTTUmpmmpmmm
  | 263 => pathTTUmpmmpmmpmm
  | 264 => pathTTUmpmmpmmpmpm
  | 265 => pathTTUmpmmpmmpmpp
  | 266 => pathTTUmpmmpmmpp
  | 267 => pathTTUmpmmpmp
  | 268 => pathTTUmpmmpp
  | 269 => pathTTUmpmpmmm
  | 270 => pathTTUmpmpmmp
  | 271 => pathTTUmpmpmp
  | 272 => pathTTUmpmpp
  | 273 => pathTTUmppmmmmmmmm
  | 274 => pathTTUmppmmmmmmmp
  | 275 => pathTTUmppmmmmmmpm
  | 276 => pathTTUmppmmmmmmpp
  | 277 => pathTTUmppmmmmmpm
  | 278 => pathTTUmppmmmmmppm
  | 279 => pathTTUmppmmmmmpppm
  | 280 => pathTTUmppmmmmmppppm
  | 281 => pathTTUmppmmmmmppppp
  | 282 => pathTTUmppmmmmpmm
  | 283 => pathTTUmppmmmmpmpm
  | 284 => pathTTUmppmmmmpmppm
  | 285 => pathTTUmppmmmmpmppp
  | 286 => pathTTUmppmmmmpp
  | 287 => pathTTUmppmmmp
  | 288 => pathTTUmppmmpmmm
  | 289 => pathTTUmppmmpmmp
  | 290 => pathTTUmppmmpmp
  | 291 => pathTTUmppmmpp
  | 292 => pathTTUmppmp
  | 293 => pathTTUmpppm
  | 294 => pathTTUmpppp
  | 295 => pathTTUpmmmm
  | 296 => pathTTUpmmmpmmmmm
  | 297 => pathTTUpmmmpmmmmp
  | 298 => pathTTUpmmmpmmmp
  | 299 => pathTTUpmmmpmmp
  | 300 => pathTTUpmmmpmp
  | 301 => pathTTUpmmmpp
  | 302 => pathTTUpmmpmm
  | 303 => pathTTUpmmpmp
  | 304 => pathTTUpmmppmmmmm
  | 305 => pathTTUpmmppmmmmp
  | 306 => pathTTUpmmppmmmp
  | 307 => pathTTUpmmppmmp
  | 308 => pathTTUpmmppmp
  | 309 => pathTTUpmmppp
  | 310 => pathTTUpmpmm
  | 311 => pathTTUpmpmpmmmm
  | 312 => pathTTUpmpmpmmmp
  | 313 => pathTTUpmpmpmmp
  | 314 => pathTTUpmpmpmp
  | 315 => pathTTUpmpmpp
  | 316 => pathTTUpmppmm
  | 317 => pathTTUpmppmp
  | 318 => pathTTUpmpppmmmm
  | 319 => pathTTUpmpppmmmp
  | 320 => pathTTUpmpppmmp
  | 321 => pathTTUpmpppmp
  | 322 => pathTTUpmpppp
  | 323 => pathTTUppmmm
  | 324 => pathTTUppmmpmmm
  | 325 => pathTTUppmmpmmp
  | 326 => pathTTUppmmpmp
  | 327 => pathTTUppmmpp
  | 328 => pathTTUppmpmmmmmm
  | 329 => pathTTUppmpmmmmmpmm
  | 330 => pathTTUppmpmmmmmpmp
  | 331 => pathTTUppmpmmmmmppm
  | 332 => pathTTUppmpmmmmmpppm
  | 333 => pathTTUppmpmmmmmpppp
  | 334 => pathTTUppmpmmmmpmm
  | 335 => pathTTUppmpmmmmpmp
  | 336 => pathTTUppmpmmmmppm
  | 337 => pathTTUppmpmmmmpppm
  | 338 => pathTTUppmpmmmmppppm
  | 339 => pathTTUppmpmmmmpppppm
  | 340 => pathTTUppmpmmmmppppppm
  | 341 => pathTTUppmpmmmmppppppp
  | 342 => pathTTUppmpmmmpm
  | 343 => pathTTUppmpmmmpp
  | 344 => pathTTUppmpmmpmm
  | 345 => pathTTUppmpmmpmp
  | 346 => pathTTUppmpmmpp
  | 347 => pathTTUppmpmp
  | 348 => pathTTUppmpp
  | 349 => pathTTUpppmm
  | 350 => pathTTUpppmpmmmm
  | 351 => pathTTUpppmpmmmpm
  | 352 => pathTTUpppmpmmmppm
  | 353 => pathTTUpppmpmmmppp
  | 354 => pathTTUpppmpmmpmm
  | 355 => pathTTUpppmpmmpmp
  | 356 => pathTTUpppmpmmpp
  | 357 => pathTTUpppmpmp
  | 358 => pathTTUpppmpp
  | 359 => pathTTUppppmmmmmm
  | 360 => pathTTUppppmmmmmpm
  | 361 => pathTTUppppmmmmmpp
  | 362 => pathTTUppppmmmmpmm
  | 363 => pathTTUppppmmmmpmpm
  | 364 => pathTTUppppmmmmpmpp
  | 365 => pathTTUppppmmmmppm
  | 366 => pathTTUppppmmmmpppm
  | 367 => pathTTUppppmmmmpppp
  | 368 => pathTTUppppmmmp
  | 369 => pathTTUppppmmpmm
  | 370 => pathTTUppppmmpmp
  | 371 => pathTTUppppmmpp
  | 372 => pathTTUppppmpm
  | 373 => pathTTUppppmpp
  | 374 => pathTTUppppp
  | _ => []

def leafMode : ℕ → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 0
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 0
  | 40 => 0
  | 41 => 0
  | 42 => 0
  | 43 => 0
  | 44 => 0
  | 45 => 0
  | 46 => 0
  | 47 => 0
  | 48 => 0
  | 49 => 0
  | 50 => 0
  | 51 => 0
  | 52 => 0
  | 53 => 0
  | 54 => 0
  | 55 => 0
  | 56 => 0
  | 57 => 0
  | 58 => 0
  | 59 => 0
  | 60 => 0
  | 61 => 0
  | 62 => 0
  | 63 => 0
  | 64 => 0
  | 65 => 0
  | 66 => 0
  | 67 => 0
  | 68 => 0
  | 69 => 0
  | 70 => 0
  | 71 => 0
  | 72 => 0
  | 73 => 0
  | 74 => 0
  | 75 => 0
  | 76 => 0
  | 77 => 0
  | 78 => 0
  | 79 => 0
  | 80 => 0
  | 81 => 0
  | 82 => 0
  | 83 => 0
  | 84 => 0
  | 85 => 0
  | 86 => 0
  | 87 => 0
  | 88 => 0
  | 89 => 0
  | 90 => 0
  | 91 => 0
  | 92 => 0
  | 93 => 0
  | 94 => 0
  | 95 => 0
  | 96 => 0
  | 97 => 0
  | 98 => 0
  | 99 => 0
  | 100 => 0
  | 101 => 0
  | 102 => 0
  | 103 => 0
  | 104 => 0
  | 105 => 0
  | 106 => 0
  | 107 => 0
  | 108 => 0
  | 109 => 0
  | 110 => 0
  | 111 => 0
  | 112 => 0
  | 113 => 0
  | 114 => 0
  | 115 => 0
  | 116 => 0
  | 117 => 0
  | 118 => 0
  | 119 => 0
  | 120 => 0
  | 121 => 0
  | 122 => 0
  | 123 => 0
  | 124 => 0
  | 125 => 0
  | 126 => 0
  | 127 => 0
  | 128 => 0
  | 129 => 0
  | 130 => 0
  | 131 => 0
  | 132 => 0
  | 133 => 0
  | 134 => 0
  | 135 => 0
  | 136 => 0
  | 137 => 0
  | 138 => 0
  | 139 => 0
  | 140 => 0
  | 141 => 0
  | 142 => 0
  | 143 => 0
  | 144 => 0
  | 145 => 0
  | 146 => 1
  | 147 => 1
  | 148 => 1
  | 149 => 1
  | 150 => 1
  | 151 => 1
  | 152 => 1
  | 153 => 1
  | 154 => 1
  | 155 => 1
  | 156 => 1
  | 157 => 1
  | 158 => 1
  | 159 => 1
  | 160 => 1
  | 161 => 1
  | 162 => 1
  | 163 => 1
  | 164 => 1
  | 165 => 1
  | 166 => 1
  | 167 => 1
  | 168 => 1
  | 169 => 1
  | 170 => 1
  | 171 => 1
  | 172 => 1
  | 173 => 1
  | 174 => 1
  | 175 => 1
  | 176 => 1
  | 177 => 1
  | 178 => 1
  | 179 => 1
  | 180 => 1
  | 181 => 1
  | 182 => 1
  | 183 => 1
  | 184 => 1
  | 185 => 1
  | 186 => 1
  | 187 => 1
  | 188 => 1
  | 189 => 1
  | 190 => 1
  | 191 => 1
  | 192 => 1
  | 193 => 1
  | 194 => 1
  | 195 => 1
  | 196 => 1
  | 197 => 1
  | 198 => 1
  | 199 => 1
  | 200 => 1
  | 201 => 1
  | 202 => 1
  | 203 => 1
  | 204 => 1
  | 205 => 1
  | 206 => 1
  | 207 => 1
  | 208 => 1
  | 209 => 1
  | 210 => 1
  | 211 => 1
  | 212 => 1
  | 213 => 1
  | 214 => 1
  | 215 => 1
  | 216 => 1
  | 217 => 1
  | 218 => 1
  | 219 => 1
  | 220 => 1
  | 221 => 1
  | 222 => 1
  | 223 => 1
  | 224 => 1
  | 225 => 1
  | 226 => 1
  | 227 => 2
  | 228 => 2
  | 229 => 2
  | 230 => 2
  | 231 => 2
  | 232 => 2
  | 233 => 2
  | 234 => 2
  | 235 => 2
  | 236 => 2
  | 237 => 2
  | 238 => 2
  | 239 => 2
  | 240 => 2
  | 241 => 2
  | 242 => 2
  | 243 => 2
  | 244 => 2
  | 245 => 2
  | 246 => 2
  | 247 => 2
  | 248 => 2
  | 249 => 2
  | 250 => 2
  | 251 => 2
  | 252 => 2
  | 253 => 2
  | 254 => 2
  | 255 => 2
  | 256 => 2
  | 257 => 2
  | 258 => 2
  | 259 => 2
  | 260 => 2
  | 261 => 2
  | 262 => 2
  | 263 => 2
  | 264 => 2
  | 265 => 2
  | 266 => 2
  | 267 => 2
  | 268 => 2
  | 269 => 2
  | 270 => 2
  | 271 => 2
  | 272 => 2
  | 273 => 2
  | 274 => 2
  | 275 => 2
  | 276 => 2
  | 277 => 2
  | 278 => 2
  | 279 => 2
  | 280 => 2
  | 281 => 2
  | 282 => 2
  | 283 => 2
  | 284 => 2
  | 285 => 2
  | 286 => 2
  | 287 => 2
  | 288 => 2
  | 289 => 2
  | 290 => 2
  | 291 => 2
  | 292 => 2
  | 293 => 2
  | 294 => 2
  | 295 => 2
  | 296 => 2
  | 297 => 2
  | 298 => 2
  | 299 => 2
  | 300 => 2
  | 301 => 2
  | 302 => 2
  | 303 => 2
  | 304 => 2
  | 305 => 2
  | 306 => 2
  | 307 => 2
  | 308 => 2
  | 309 => 2
  | 310 => 2
  | 311 => 2
  | 312 => 2
  | 313 => 2
  | 314 => 2
  | 315 => 2
  | 316 => 2
  | 317 => 2
  | 318 => 2
  | 319 => 2
  | 320 => 2
  | 321 => 2
  | 322 => 2
  | 323 => 2
  | 324 => 2
  | 325 => 2
  | 326 => 2
  | 327 => 2
  | 328 => 2
  | 329 => 2
  | 330 => 2
  | 331 => 2
  | 332 => 2
  | 333 => 2
  | 334 => 2
  | 335 => 2
  | 336 => 2
  | 337 => 2
  | 338 => 2
  | 339 => 2
  | 340 => 2
  | 341 => 2
  | 342 => 2
  | 343 => 2
  | 344 => 2
  | 345 => 2
  | 346 => 2
  | 347 => 2
  | 348 => 2
  | 349 => 2
  | 350 => 2
  | 351 => 2
  | 352 => 2
  | 353 => 2
  | 354 => 2
  | 355 => 2
  | 356 => 2
  | 357 => 2
  | 358 => 2
  | 359 => 2
  | 360 => 2
  | 361 => 2
  | 362 => 2
  | 363 => 2
  | 364 => 2
  | 365 => 2
  | 366 => 2
  | 367 => 2
  | 368 => 2
  | 369 => 2
  | 370 => 2
  | 371 => 2
  | 372 => 2
  | 373 => 2
  | 374 => 2
  | _ => 0

def treeUTT : Cover.Tree Pentagon.Split :=
  .node ⟨(3,8,9),by decide⟩ [
    .node ⟨(7,8,9),by decide⟩ [
      .node ⟨(2,5,6),by decide⟩ [
        .node ⟨(0,5,7),by decide⟩ [
          .node ⟨(0,5,8),by decide⟩ [
            .closed 0,
            .closed 1],
          .node ⟨(0,6,7),by decide⟩ [
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(2,7,8),by decide⟩ [
                  .closed 2,
                  .closed 3],
                .closed 4],
              .closed 5],
            .closed 6]],
        .node ⟨(0,5,7),by decide⟩ [
          .node ⟨(0,5,8),by decide⟩ [
            .closed 7,
            .closed 8],
          .node ⟨(0,6,7),by decide⟩ [
            .node ⟨(0,6,8),by decide⟩ [
              .closed 9,
              .closed 10],
            .closed 11]]],
      .node ⟨(2,5,6),by decide⟩ [
        .node ⟨(0,5,7),by decide⟩ [
          .closed 12,
          .node ⟨(0,6,7),by decide⟩ [
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(2,7,8),by decide⟩ [
                  .closed 13,
                  .closed 14],
                .closed 15],
              .closed 16],
            .closed 17]],
        .node ⟨(0,5,7),by decide⟩ [
          .closed 18,
          .node ⟨(0,6,7),by decide⟩ [
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .closed 19,
                .closed 20],
              .closed 21],
            .closed 22]]]],
    .node ⟨(4,8,9),by decide⟩ [
      .node ⟨(2,5,6),by decide⟩ [
        .node ⟨(0,5,7),by decide⟩ [
          .node ⟨(0,5,8),by decide⟩ [
            .closed 23,
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(2,7,8),by decide⟩ [
                  .node ⟨(2,7,9),by decide⟩ [
                    .node ⟨(1,8,9),by decide⟩ [
                      .node ⟨(1,3,7),by decide⟩ [
                        .node ⟨(2,4,7),by decide⟩ [
                          .closed 24,
                          .closed 25],
                        .closed 26],
                      .closed 27],
                    .closed 28],
                  .closed 29],
                .closed 30],
              .closed 31]],
          .node ⟨(0,6,7),by decide⟩ [
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(2,7,8),by decide⟩ [
                  .node ⟨(2,7,9),by decide⟩ [
                    .node ⟨(1,8,9),by decide⟩ [
                      .node ⟨(1,3,7),by decide⟩ [
                        .node ⟨(2,4,7),by decide⟩ [
                          .node ⟨(0,3,5),by decide⟩ [
                            .node ⟨(0,4,6),by decide⟩ [
                              .node ⟨(3,6,7),by decide⟩ [
                                .node ⟨(5,7,8),by decide⟩ [
                                  .node ⟨(5,7,9),by decide⟩ [
                                    .closed 32,
                                    .closed 33],
                                  .closed 34],
                                .node ⟨(5,7,8),by decide⟩ [
                                  .closed 35,
                                  .closed 36]],
                              .closed 37],
                            .closed 38],
                          .node ⟨(0,3,5),by decide⟩ [
                            .node ⟨(0,4,6),by decide⟩ [
                              .node ⟨(3,6,7),by decide⟩ [
                                .closed 39,
                                .closed 40],
                              .node ⟨(3,6,7),by decide⟩ [
                                .closed 41,
                                .node ⟨(4,5,7),by decide⟩ [
                                  .closed 42,
                                  .node ⟨(5,7,8),by decide⟩ [
                                    .closed 43,
                                    .closed 44]]]],
                            .closed 45]],
                        .node ⟨(2,4,7),by decide⟩ [
                          .closed 46,
                          .node ⟨(0,3,5),by decide⟩ [
                            .closed 47,
                            .closed 48]]],
                      .closed 49],
                    .node ⟨(1,8,9),by decide⟩ [
                      .node ⟨(1,3,7),by decide⟩ [
                        .node ⟨(0,3,5),by decide⟩ [
                          .node ⟨(0,4,6),by decide⟩ [
                            .node ⟨(3,6,7),by decide⟩ [
                              .closed 50,
                              .closed 51],
                            .closed 52],
                          .closed 53],
                        .closed 54],
                      .closed 55]],
                  .closed 56],
                .closed 57],
              .closed 58],
            .closed 59]],
        .node ⟨(0,5,7),by decide⟩ [
          .node ⟨(0,5,8),by decide⟩ [
            .node ⟨(0,5,9),by decide⟩ [
              .node ⟨(2,7,8),by decide⟩ [
                .node ⟨(2,7,9),by decide⟩ [
                  .node ⟨(1,8,9),by decide⟩ [
                    .closed 60,
                    .closed 61],
                  .closed 62],
                .closed 63],
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(2,7,8),by decide⟩ [
                  .node ⟨(2,7,9),by decide⟩ [
                    .closed 64,
                    .node ⟨(1,8,9),by decide⟩ [
                      .closed 65,
                      .closed 66]],
                  .closed 67],
                .closed 68]],
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(2,7,8),by decide⟩ [
                  .node ⟨(2,7,9),by decide⟩ [
                    .closed 69,
                    .node ⟨(1,8,9),by decide⟩ [
                      .node ⟨(1,3,7),by decide⟩ [
                        .node ⟨(5,6,7),by decide⟩ [
                          .closed 70,
                          .closed 71],
                        .closed 72],
                      .closed 73]],
                  .closed 74],
                .closed 75],
              .closed 76]],
          .node ⟨(0,6,7),by decide⟩ [
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(2,7,8),by decide⟩ [
                  .node ⟨(2,7,9),by decide⟩ [
                    .node ⟨(1,8,9),by decide⟩ [
                      .closed 77,
                      .closed 78],
                    .node ⟨(1,8,9),by decide⟩ [
                      .node ⟨(1,3,7),by decide⟩ [
                        .node ⟨(0,3,5),by decide⟩ [
                          .closed 79,
                          .closed 80],
                        .closed 81],
                      .closed 82]],
                  .closed 83],
                .closed 84],
              .node ⟨(2,7,8),by decide⟩ [
                .closed 85,
                .closed 86]],
            .closed 87]]],
      .node ⟨(2,5,6),by decide⟩ [
        .node ⟨(0,5,7),by decide⟩ [
          .node ⟨(0,5,8),by decide⟩ [
            .closed 88,
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(2,7,8),by decide⟩ [
                  .node ⟨(2,7,9),by decide⟩ [
                    .node ⟨(1,3,7),by decide⟩ [
                      .node ⟨(2,4,7),by decide⟩ [
                        .closed 89,
                        .closed 90],
                      .closed 91],
                    .closed 92],
                  .closed 93],
                .closed 94],
              .closed 95]],
          .node ⟨(0,6,7),by decide⟩ [
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(2,7,8),by decide⟩ [
                  .node ⟨(2,7,9),by decide⟩ [
                    .node ⟨(1,3,7),by decide⟩ [
                      .node ⟨(2,4,7),by decide⟩ [
                        .node ⟨(0,3,5),by decide⟩ [
                          .node ⟨(0,4,6),by decide⟩ [
                            .node ⟨(3,6,7),by decide⟩ [
                              .node ⟨(5,7,8),by decide⟩ [
                                .node ⟨(5,7,9),by decide⟩ [
                                  .closed 96,
                                  .closed 97],
                                .closed 98],
                              .closed 99],
                            .closed 100],
                          .closed 101],
                        .node ⟨(0,3,5),by decide⟩ [
                          .node ⟨(0,4,6),by decide⟩ [
                            .node ⟨(3,6,7),by decide⟩ [
                              .closed 102,
                              .closed 103],
                            .closed 104],
                          .closed 105]],
                      .node ⟨(2,4,7),by decide⟩ [
                        .node ⟨(0,3,5),by decide⟩ [
                          .closed 106,
                          .closed 107],
                        .closed 108]],
                    .closed 109],
                  .closed 110],
                .node ⟨(2,7,8),by decide⟩ [
                  .closed 111,
                  .closed 112]],
              .closed 113],
            .closed 114]],
        .node ⟨(0,5,7),by decide⟩ [
          .node ⟨(0,5,8),by decide⟩ [
            .node ⟨(0,5,9),by decide⟩ [
              .node ⟨(2,7,8),by decide⟩ [
                .node ⟨(2,7,9),by decide⟩ [
                  .node ⟨(1,3,7),by decide⟩ [
                    .node ⟨(2,4,7),by decide⟩ [
                      .closed 115,
                      .closed 116],
                    .closed 117],
                  .closed 118],
                .closed 119],
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(2,7,8),by decide⟩ [
                  .node ⟨(2,7,9),by decide⟩ [
                    .node ⟨(1,3,7),by decide⟩ [
                      .node ⟨(2,4,7),by decide⟩ [
                        .closed 120,
                        .closed 121],
                      .closed 122],
                    .node ⟨(1,3,7),by decide⟩ [
                      .closed 123,
                      .closed 124]],
                  .closed 125],
                .closed 126]],
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(2,7,8),by decide⟩ [
                  .node ⟨(2,7,9),by decide⟩ [
                    .node ⟨(1,3,7),by decide⟩ [
                      .node ⟨(2,4,7),by decide⟩ [
                        .node ⟨(5,6,7),by decide⟩ [
                          .closed 127,
                          .closed 128],
                        .closed 129],
                      .closed 130],
                    .closed 131],
                  .closed 132],
                .closed 133],
              .closed 134]],
          .node ⟨(0,6,7),by decide⟩ [
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(2,7,8),by decide⟩ [
                  .node ⟨(2,7,9),by decide⟩ [
                    .node ⟨(1,3,7),by decide⟩ [
                      .node ⟨(2,4,7),by decide⟩ [
                        .node ⟨(0,3,5),by decide⟩ [
                          .node ⟨(0,4,6),by decide⟩ [
                            .closed 135,
                            .closed 136],
                          .closed 137],
                        .closed 138],
                      .node ⟨(2,4,7),by decide⟩ [
                        .closed 139,
                        .closed 140]],
                    .closed 141],
                  .closed 142],
                .closed 143],
              .closed 144],
            .closed 145]]]]]

def treeTUT : Cover.Tree Pentagon.Split :=
  .node ⟨(3,7,9),by decide⟩ [
    .node ⟨(2,5,6),by decide⟩ [
      .node ⟨(0,5,7),by decide⟩ [
        .closed 146,
        .node ⟨(0,6,7),by decide⟩ [
          .node ⟨(0,6,8),by decide⟩ [
            .node ⟨(0,6,9),by decide⟩ [
              .node ⟨(1,7,8),by decide⟩ [
                .node ⟨(2,7,9),by decide⟩ [
                  .node ⟨(1,3,8),by decide⟩ [
                    .closed 147,
                    .closed 148],
                  .closed 149],
                .closed 150],
              .closed 151],
            .closed 152],
          .closed 153]],
      .node ⟨(0,5,7),by decide⟩ [
        .node ⟨(0,5,8),by decide⟩ [
          .closed 154,
          .closed 155],
        .node ⟨(0,6,7),by decide⟩ [
          .node ⟨(0,6,8),by decide⟩ [
            .closed 156,
            .closed 157],
          .closed 158]]],
    .node ⟨(4,7,9),by decide⟩ [
      .node ⟨(2,5,6),by decide⟩ [
        .node ⟨(0,5,7),by decide⟩ [
          .closed 159,
          .node ⟨(0,6,7),by decide⟩ [
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(1,7,8),by decide⟩ [
                  .node ⟨(1,7,9),by decide⟩ [
                    .node ⟨(2,8,9),by decide⟩ [
                      .node ⟨(1,3,8),by decide⟩ [
                        .closed 160,
                        .closed 161],
                      .closed 162],
                    .closed 163],
                  .closed 164],
                .closed 165],
              .closed 166],
            .closed 167]],
        .node ⟨(0,5,7),by decide⟩ [
          .closed 168,
          .node ⟨(0,6,7),by decide⟩ [
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(1,7,8),by decide⟩ [
                  .node ⟨(1,7,9),by decide⟩ [
                    .closed 169,
                    .closed 170],
                  .closed 171],
                .closed 172],
              .closed 173],
            .closed 174]]],
      .node ⟨(2,5,6),by decide⟩ [
        .node ⟨(0,5,7),by decide⟩ [
          .node ⟨(0,5,8),by decide⟩ [
            .closed 175,
            .closed 176],
          .node ⟨(0,6,7),by decide⟩ [
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(1,7,8),by decide⟩ [
                  .node ⟨(2,8,9),by decide⟩ [
                    .node ⟨(1,3,8),by decide⟩ [
                      .node ⟨(2,4,8),by decide⟩ [
                        .node ⟨(0,3,5),by decide⟩ [
                          .node ⟨(0,4,6),by decide⟩ [
                            .node ⟨(3,6,8),by decide⟩ [
                              .node ⟨(5,8,9),by decide⟩ [
                                .node ⟨(6,7,8),by decide⟩ [
                                  .closed 177,
                                  .closed 178],
                                .closed 179],
                              .closed 180],
                            .closed 181],
                          .closed 182],
                        .node ⟨(0,3,5),by decide⟩ [
                          .node ⟨(0,4,6),by decide⟩ [
                            .node ⟨(3,6,8),by decide⟩ [
                              .node ⟨(5,8,9),by decide⟩ [
                                .node ⟨(6,7,8),by decide⟩ [
                                  .closed 183,
                                  .closed 184],
                                .closed 185],
                              .closed 186],
                            .node ⟨(3,6,8),by decide⟩ [
                              .node ⟨(4,5,8),by decide⟩ [
                                .closed 187,
                                .node ⟨(5,8,9),by decide⟩ [
                                  .closed 188,
                                  .closed 189]],
                              .closed 190]],
                          .node ⟨(0,4,6),by decide⟩ [
                            .closed 191,
                            .node ⟨(4,5,8),by decide⟩ [
                              .closed 192,
                              .node ⟨(5,8,9),by decide⟩ [
                                .closed 193,
                                .closed 194]]]]],
                      .node ⟨(2,4,8),by decide⟩ [
                        .node ⟨(0,3,5),by decide⟩ [
                          .node ⟨(0,4,6),by decide⟩ [
                            .closed 195,
                            .closed 196],
                          .node ⟨(0,4,6),by decide⟩ [
                            .closed 197,
                            .closed 198]],
                        .node ⟨(0,3,5),by decide⟩ [
                          .closed 199,
                          .node ⟨(0,4,6),by decide⟩ [
                            .closed 200,
                            .node ⟨(4,5,8),by decide⟩ [
                              .closed 201,
                              .node ⟨(5,8,9),by decide⟩ [
                                .closed 202,
                                .closed 203]]]]]],
                    .closed 204],
                  .closed 205],
                .closed 206],
              .closed 207],
            .closed 208]],
        .node ⟨(0,5,7),by decide⟩ [
          .node ⟨(0,5,8),by decide⟩ [
            .node ⟨(0,5,9),by decide⟩ [
              .closed 209,
              .closed 210],
            .closed 211],
          .node ⟨(0,6,7),by decide⟩ [
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(1,7,8),by decide⟩ [
                  .node ⟨(2,8,9),by decide⟩ [
                    .node ⟨(1,3,8),by decide⟩ [
                      .node ⟨(2,4,8),by decide⟩ [
                        .node ⟨(0,3,5),by decide⟩ [
                          .closed 212,
                          .closed 213],
                        .node ⟨(0,3,5),by decide⟩ [
                          .closed 214,
                          .closed 215]],
                      .node ⟨(2,4,8),by decide⟩ [
                        .node ⟨(0,3,5),by decide⟩ [
                          .closed 216,
                          .node ⟨(0,4,6),by decide⟩ [
                            .closed 217,
                            .closed 218]],
                        .node ⟨(0,3,5),by decide⟩ [
                          .closed 219,
                          .node ⟨(0,4,6),by decide⟩ [
                            .closed 220,
                            .closed 221]]]],
                    .closed 222],
                  .closed 223],
                .closed 224],
              .closed 225],
            .closed 226]]]]]

def treeTTU : Cover.Tree Pentagon.Split :=
  .node ⟨(3,7,8),by decide⟩ [
    .node ⟨(2,5,6),by decide⟩ [
      .node ⟨(0,5,7),by decide⟩ [
        .node ⟨(0,5,8),by decide⟩ [
          .closed 227,
          .closed 228],
        .node ⟨(0,6,7),by decide⟩ [
          .node ⟨(0,6,8),by decide⟩ [
            .node ⟨(0,6,9),by decide⟩ [
              .node ⟨(2,7,8),by decide⟩ [
                .node ⟨(1,7,9),by decide⟩ [
                  .node ⟨(1,3,9),by decide⟩ [
                    .node ⟨(2,4,9),by decide⟩ [
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 229,
                        .closed 230],
                      .node ⟨(0,3,5),by decide⟩ [
                        .node ⟨(0,4,6),by decide⟩ [
                          .closed 231,
                          .node ⟨(3,6,9),by decide⟩ [
                            .node ⟨(4,5,9),by decide⟩ [
                              .node ⟨(5,7,8),by decide⟩ [
                                .closed 232,
                                .closed 233],
                              .closed 234],
                            .closed 235]],
                        .node ⟨(0,4,6),by decide⟩ [
                          .closed 236,
                          .node ⟨(4,5,9),by decide⟩ [
                            .closed 237,
                            .closed 238]]]],
                    .node ⟨(2,4,9),by decide⟩ [
                      .closed 239,
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 240,
                        .node ⟨(0,4,6),by decide⟩ [
                          .closed 241,
                          .node ⟨(4,5,9),by decide⟩ [
                            .node ⟨(5,7,8),by decide⟩ [
                              .closed 242,
                              .closed 243],
                            .node ⟨(5,7,8),by decide⟩ [
                              .closed 244,
                              .node ⟨(6,7,9),by decide⟩ [
                                .closed 245,
                                .node ⟨(6,8,9),by decide⟩ [
                                  .closed 246,
                                  .closed 247]]]]]]]],
                  .node ⟨(1,8,9),by decide⟩ [
                    .node ⟨(2,4,9),by decide⟩ [
                      .closed 248,
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 249,
                        .node ⟨(0,4,6),by decide⟩ [
                          .closed 250,
                          .node ⟨(4,5,9),by decide⟩ [
                            .closed 251,
                            .closed 252]]]],
                    .closed 253]],
                .closed 254],
              .node ⟨(2,7,8),by decide⟩ [
                .node ⟨(1,7,9),by decide⟩ [
                  .node ⟨(1,3,9),by decide⟩ [
                    .closed 255,
                    .closed 256],
                  .closed 257],
                .closed 258]],
            .closed 259],
          .closed 260]],
      .node ⟨(0,5,7),by decide⟩ [
        .node ⟨(0,5,8),by decide⟩ [
          .node ⟨(0,5,9),by decide⟩ [
            .closed 261,
            .node ⟨(0,6,9),by decide⟩ [
              .node ⟨(2,7,8),by decide⟩ [
                .node ⟨(1,7,9),by decide⟩ [
                  .closed 262,
                  .node ⟨(1,8,9),by decide⟩ [
                    .node ⟨(2,4,9),by decide⟩ [
                      .closed 263,
                      .node ⟨(5,6,7),by decide⟩ [
                        .closed 264,
                        .closed 265]],
                    .closed 266]],
                .closed 267],
              .closed 268]],
          .node ⟨(0,6,8),by decide⟩ [
            .node ⟨(0,6,9),by decide⟩ [
              .node ⟨(2,7,8),by decide⟩ [
                .closed 269,
                .closed 270],
              .closed 271],
            .closed 272]],
        .node ⟨(0,6,7),by decide⟩ [
          .node ⟨(0,6,8),by decide⟩ [
            .node ⟨(0,6,9),by decide⟩ [
              .node ⟨(2,7,8),by decide⟩ [
                .node ⟨(1,7,9),by decide⟩ [
                  .node ⟨(1,3,9),by decide⟩ [
                    .node ⟨(2,4,9),by decide⟩ [
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 273,
                        .closed 274],
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 275,
                        .closed 276]],
                    .node ⟨(2,4,9),by decide⟩ [
                      .closed 277,
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 278,
                        .node ⟨(0,4,6),by decide⟩ [
                          .closed 279,
                          .node ⟨(3,5,6),by decide⟩ [
                            .closed 280,
                            .closed 281]]]]],
                  .node ⟨(1,8,9),by decide⟩ [
                    .node ⟨(2,4,9),by decide⟩ [
                      .closed 282,
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 283,
                        .node ⟨(0,4,6),by decide⟩ [
                          .closed 284,
                          .closed 285]]],
                    .closed 286]],
                .closed 287],
              .node ⟨(2,7,8),by decide⟩ [
                .node ⟨(1,7,9),by decide⟩ [
                  .node ⟨(1,3,9),by decide⟩ [
                    .closed 288,
                    .closed 289],
                  .closed 290],
                .closed 291]],
            .closed 292],
          .node ⟨(2,7,8),by decide⟩ [
            .closed 293,
            .closed 294]]]],
    .node ⟨(4,7,8),by decide⟩ [
      .node ⟨(7,8,9),by decide⟩ [
        .node ⟨(2,5,6),by decide⟩ [
          .node ⟨(0,5,7),by decide⟩ [
            .closed 295,
            .node ⟨(0,6,7),by decide⟩ [
              .node ⟨(0,6,8),by decide⟩ [
                .node ⟨(0,6,9),by decide⟩ [
                  .node ⟨(1,7,8),by decide⟩ [
                    .node ⟨(1,7,9),by decide⟩ [
                      .closed 296,
                      .closed 297],
                    .closed 298],
                  .closed 299],
                .closed 300],
              .closed 301]],
          .node ⟨(0,5,7),by decide⟩ [
            .node ⟨(0,5,8),by decide⟩ [
              .closed 302,
              .closed 303],
            .node ⟨(0,6,7),by decide⟩ [
              .node ⟨(0,6,8),by decide⟩ [
                .node ⟨(0,6,9),by decide⟩ [
                  .node ⟨(1,7,8),by decide⟩ [
                    .node ⟨(1,7,9),by decide⟩ [
                      .closed 304,
                      .closed 305],
                    .closed 306],
                  .closed 307],
                .closed 308],
              .closed 309]]],
        .node ⟨(2,5,6),by decide⟩ [
          .node ⟨(0,5,7),by decide⟩ [
            .closed 310,
            .node ⟨(0,6,7),by decide⟩ [
              .node ⟨(0,6,8),by decide⟩ [
                .node ⟨(0,6,9),by decide⟩ [
                  .node ⟨(1,7,8),by decide⟩ [
                    .closed 311,
                    .closed 312],
                  .closed 313],
                .closed 314],
              .closed 315]],
          .node ⟨(0,5,7),by decide⟩ [
            .node ⟨(0,5,8),by decide⟩ [
              .closed 316,
              .closed 317],
            .node ⟨(0,6,7),by decide⟩ [
              .node ⟨(0,6,8),by decide⟩ [
                .node ⟨(0,6,9),by decide⟩ [
                  .node ⟨(1,7,8),by decide⟩ [
                    .closed 318,
                    .closed 319],
                  .closed 320],
                .closed 321],
              .closed 322]]]],
      .node ⟨(2,5,6),by decide⟩ [
        .node ⟨(0,5,7),by decide⟩ [
          .node ⟨(0,5,8),by decide⟩ [
            .closed 323,
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(1,7,9),by decide⟩ [
                  .closed 324,
                  .closed 325],
                .closed 326],
              .closed 327]],
          .node ⟨(0,6,7),by decide⟩ [
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(1,7,9),by decide⟩ [
                  .node ⟨(1,3,9),by decide⟩ [
                    .node ⟨(2,4,9),by decide⟩ [
                      .closed 328,
                      .node ⟨(0,3,5),by decide⟩ [
                        .node ⟨(0,4,6),by decide⟩ [
                          .closed 329,
                          .closed 330],
                        .node ⟨(0,4,6),by decide⟩ [
                          .closed 331,
                          .node ⟨(4,5,9),by decide⟩ [
                            .closed 332,
                            .closed 333]]]],
                    .node ⟨(2,4,9),by decide⟩ [
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 334,
                        .closed 335],
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 336,
                        .node ⟨(0,4,6),by decide⟩ [
                          .closed 337,
                          .node ⟨(4,5,9),by decide⟩ [
                            .closed 338,
                            .node ⟨(6,7,9),by decide⟩ [
                              .closed 339,
                              .node ⟨(6,8,9),by decide⟩ [
                                .closed 340,
                                .closed 341]]]]]]],
                  .node ⟨(1,8,9),by decide⟩ [
                    .closed 342,
                    .closed 343]],
                .node ⟨(1,7,9),by decide⟩ [
                  .node ⟨(1,3,9),by decide⟩ [
                    .closed 344,
                    .closed 345],
                  .closed 346]],
              .closed 347],
            .closed 348]],
        .node ⟨(0,5,7),by decide⟩ [
          .node ⟨(0,5,8),by decide⟩ [
            .closed 349,
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(1,7,9),by decide⟩ [
                  .node ⟨(1,3,9),by decide⟩ [
                    .closed 350,
                    .node ⟨(2,4,9),by decide⟩ [
                      .closed 351,
                      .node ⟨(0,4,6),by decide⟩ [
                        .closed 352,
                        .closed 353]]],
                  .node ⟨(1,8,9),by decide⟩ [
                    .node ⟨(2,4,9),by decide⟩ [
                      .closed 354,
                      .closed 355],
                    .closed 356]],
                .closed 357],
              .closed 358]],
          .node ⟨(0,6,7),by decide⟩ [
            .node ⟨(0,6,8),by decide⟩ [
              .node ⟨(0,6,9),by decide⟩ [
                .node ⟨(1,7,9),by decide⟩ [
                  .node ⟨(1,3,9),by decide⟩ [
                    .node ⟨(2,4,9),by decide⟩ [
                      .closed 359,
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 360,
                        .closed 361]],
                    .node ⟨(2,4,9),by decide⟩ [
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 362,
                        .node ⟨(0,4,6),by decide⟩ [
                          .closed 363,
                          .closed 364]],
                      .node ⟨(0,3,5),by decide⟩ [
                        .closed 365,
                        .node ⟨(0,4,6),by decide⟩ [
                          .closed 366,
                          .closed 367]]]],
                  .closed 368],
                .node ⟨(1,7,9),by decide⟩ [
                  .node ⟨(1,3,9),by decide⟩ [
                    .closed 369,
                    .closed 370],
                  .closed 371]],
              .node ⟨(1,7,9),by decide⟩ [
                .closed 372,
                .closed 373]],
            .closed 374]]]]]


end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
